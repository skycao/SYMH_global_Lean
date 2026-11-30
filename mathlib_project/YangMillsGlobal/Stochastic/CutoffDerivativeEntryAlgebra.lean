/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.CutoffEnhancementDefs
import YangMillsGlobal.Frozen.Renorm.InnerBil

/-! # Algebra of the cutoff derivative entries -/

public section

open MeasureTheory Set
open scoped TensorProduct

namespace YangMillsGlobal.Proofs.CutoffEnhancement

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Y" => NoiseSpace 𝔤 V
local notation "Y₂" => Y ⊗[ℝ] Y

/-- Internal. The connection projection of the noise space. -/
@[expose] noncomputable def derivativeConnSlot : Y →L[ℝ] Conn := WithLp.fstL 2 ℝ Conn V

/-- Internal. The Higgs projection of the noise space. -/
@[expose] noncomputable def derivativeHiggsSlot : Y →L[ℝ] V := WithLp.sndL 2 ℝ Conn V

/-- Internal. One connection coordinate of the noise space. -/
@[expose] noncomputable def derivativeCoordinate (i : Fin 2) : Y →ₗ[ℝ] 𝔤 :=
  ((PiLp.proj 2 (fun _ : Fin 2 => 𝔤) i).comp (derivativeConnSlot (V := V))).toLinearMap

/-- Internal. The Lie bracket of a pair of noise-space coordinates. -/
@[expose] noncomputable def derivativeBracketSlots (S : YMHSetting n 𝔤 V) (i j : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤 :=
  ((LinearMap.llcomp ℝ Y 𝔤 𝔤).flip (derivativeCoordinate j)).comp
    (S.bracket.comp (derivativeCoordinate i))

/-- Internal. The infinitesimal action of a connection coordinate on a Higgs vector. -/
@[expose] noncomputable def derivativeActionSlots (S : YMHSetting n 𝔤 V) (i : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] V :=
  ((LinearMap.llcomp ℝ Y V V).flip derivativeHiggsSlot.toLinearMap).comp
    ((ContinuousLinearMap.coeLM ℝ).comp (S.ρStar.comp (derivativeCoordinate i)))

/-- Internal. The contraction of the Higgs coordinates of two noise vectors. -/
@[expose] noncomputable def derivativeBilSlots (S : YMHSetting n 𝔤 V) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤 :=
  TensorProduct.curry ((bil S).comp
    (TensorProduct.map derivativeHiggsSlot.toLinearMap derivativeHiggsSlot.toLinearMap))

/-- Internal. Assemble a connection-valued forcing from its coordinate maps. -/
@[expose] noncomputable def derivativeConnOfCoordinates
    (F : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] Y :=
  TensorProduct.curry ((yInl (𝔤 := 𝔤) (V := V)).toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap.comp
      (LinearMap.pi fun i => TensorProduct.lift (F i))))

/-- Internal. The connection forcing in derivative direction `k`. -/
@[expose] noncomputable def derivativeConnQ (S : YMHSetting n 𝔤 V) (k : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] Y :=
  derivativeConnOfCoordinates fun i =>
    (2 : ℝ) • derivativeBracketSlots S k i -
      (if i = k then ∑ j : Fin 2, derivativeBracketSlots S j j else 0)

/-- Internal. The Higgs-current forcing in derivative direction `k`. -/
@[expose] noncomputable def derivativeHiggsCurrentQ (S : YMHSetting n 𝔤 V) (k : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] Y :=
  derivativeConnOfCoordinates fun i => if i = k then derivativeBilSlots S else 0

/-- Internal. The mixed forcing in derivative direction `k`. -/
@[expose] noncomputable def derivativeMixedQ (S : YMHSetting n 𝔤 V) (k : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] Y :=
  ((LinearMap.llcomp ℝ Y V Y) yInr.toLinearMap).comp ((2 : ℝ) • derivativeActionSlots S k)

/-- Internal. One coordinate of the Lie-bracket projection before lifting to tensors. -/
@[expose] noncomputable def derivativeBracketCoordinates (S : YMHSetting n 𝔤 V) (l i : Fin 2) :
    Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤 :=
  (2 : ℝ) • (derivativeBracketSlots S l i + derivativeBracketSlots S i l -
    if i = l then ∑ j : Fin 2, derivativeBracketSlots S j j else 0)

/-- Internal. The tensor projection for the two Lie-bracket entries. -/
@[expose] noncomputable def derivativeBracketProjection (S : YMHSetting n 𝔤 V) (l : Fin 2) :
    Y₂ →ₗ[ℝ] Conn :=
  (WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap.comp
    (LinearMap.pi fun i => TensorProduct.lift (derivativeBracketCoordinates S l i))

/-- Internal. The tensor projection for a connection followed by a Higgs derivative. -/
@[expose] noncomputable def derivativeActionProjection (S : YMHSetting n 𝔤 V) (l : Fin 2) :
    Y₂ →ₗ[ℝ] V :=
  TensorProduct.lift (derivativeActionSlots S l)

/-- Internal. The tensor projection used in each coordinate of the mixed-current entry. -/
@[expose] noncomputable def derivativeMixedProjection (S : YMHSetting n 𝔤 V) :
    Y₂ →ₗ[ℝ] 𝔤 :=
  TensorProduct.lift (derivativeBilSlots S)

/-- Internal. The diagonal tensor that is subtracted before projecting each derivative entry. -/
@[expose] noncomputable def derivativeDiagonal
    (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (u : Y) : Y₂ :=
  ∑ a, Q u (stdOrthonormalBasis ℝ Y a) ⊗ₜ[ℝ] stdOrthonormalBasis ℝ Y a

/-- Internal. The pointwise cubic residual after subtracting the three integral contractions. -/
@[expose] noncomputable def derivativeWickCubic
    {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) : Y₂ :=
  derivativeTriple I ϰ Q k l m ω ω ω t x -
    (contraction12 I ϰ Q k l ω m t x + contraction13 I ϰ Q k l ω m t x +
      contraction23 I ϰ Q k l ω m t x)

/-- Internal. The pointwise Wick subtraction identity for the shared contractions. -/
theorem derivativeTriple_wick_decomposition
    {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2) :
    derivativeTriple I ϰ Q k l m ω ω ω t x =
      derivativeWickCubic I ϰ Q k l ω m t x + contraction12 I ϰ Q k l ω m t x +
        contraction13 I ϰ Q k l ω m t x + contraction23 I ϰ Q k l ω m t x := by
  unfold derivativeWickCubic
  abel

/-- Internal. With integrable contractions, the Wick residual subtracts their joint integral. -/
theorem derivativeWickCubic_eq_sub_integral
    {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (I : Inputs S χ Ω) (ϰ : ℝ) (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (k l : Fin 2) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2)
    (h12 : Integrable (fun η => derivativeTriple I ϰ Q k l m η η ω t x) I.P)
    (h13 : Integrable (fun η => derivativeTriple I ϰ Q k l m η ω η t x) I.P)
    (h23 : Integrable (fun η => derivativeTriple I ϰ Q k l m ω η η t x) I.P) :
    derivativeWickCubic I ϰ Q k l ω m t x = derivativeTriple I ϰ Q k l m ω ω ω t x -
      ∫ η, (derivativeTriple I ϰ Q k l m η η ω t x +
        derivativeTriple I ϰ Q k l m η ω η t x +
        derivativeTriple I ϰ Q k l m ω η η t x) ∂I.P := by
  have h := integral_add (h12.add h13) h23
  simp only [Pi.add_apply] at h
  rw [derivativeWickCubic, contraction12, contraction13, contraction23, h, integral_add h12 h13]

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem connOfCoordinates_apply (F : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] 𝔤) (u v : Y) :
    derivativeConnOfCoordinates F u v = yInl (WithLp.toLp 2 fun i => F i u v) := by
  simp [derivativeConnOfCoordinates, TensorProduct.curry_apply]
  rfl

private theorem connQ_apply (S : YMHSetting n 𝔤 V) (k : Fin 2) (u v : Y) :
    derivativeConnQ S k u v = yInl (WithLp.toLp 2 fun i =>
      (2 : ℝ) • S.bracket (u.fst k) (v.fst i) -
        if i = k then ∑ j : Fin 2, S.bracket (u.fst j) (v.fst j) else 0) := by
  rw [derivativeConnQ, connOfCoordinates_apply]
  congr 2
  funext i
  by_cases h : i = k <;>
    simp [h, derivativeBracketSlots, derivativeCoordinate, derivativeConnSlot]

private theorem currentQ_apply (S : YMHSetting n 𝔤 V) (k : Fin 2) (u v : Y) :
    derivativeHiggsCurrentQ S k u v =
      yInl (WithLp.toLp 2 fun i => if i = k then bil S (u.snd ⊗ₜ[ℝ] v.snd) else 0) := by
  rw [derivativeHiggsCurrentQ, connOfCoordinates_apply]
  congr 2
  funext i
  by_cases h : i = k <;> simp [h, derivativeBilSlots, TensorProduct.curry_apply]
  rfl

private theorem mixedQ_apply (S : YMHSetting n 𝔤 V) (k : Fin 2) (u v : Y) :
    derivativeMixedQ S k u v = yInr ((2 : ℝ) • S.ρStar (u.fst k) v.snd) := rfl

private theorem bracketProjection_tmul (S : YMHSetting n 𝔤 V) (l i : Fin 2) (u v : Y) :
    derivativeBracketProjection S l (u ⊗ₜ[ℝ] v) i =
      (2 : ℝ) • (S.bracket (u.fst l) (v.fst i) + S.bracket (u.fst i) (v.fst l) -
        if i = l then ∑ j : Fin 2, S.bracket (u.fst j) (v.fst j) else 0) := by
  change derivativeBracketCoordinates S l i u v = _
  by_cases h : i = l <;>
    simp [h, derivativeBracketCoordinates, derivativeBracketSlots,
      derivativeCoordinate, derivativeConnSlot]

private theorem actionProjection_tmul (S : YMHSetting n 𝔤 V) (l : Fin 2) (u v : Y) :
    derivativeActionProjection S l (u ⊗ₜ[ℝ] v) = S.ρStar (u.fst l) v.snd := by
  rw [derivativeActionProjection, TensorProduct.lift.tmul]
  rfl

private theorem mixedProjection_tmul (S : YMHSetting n 𝔤 V) (u v : Y) :
    derivativeMixedProjection S (u ⊗ₜ[ℝ] v) = bil S (u.snd ⊗ₜ[ℝ] v.snd) := by
  simp [derivativeMixedProjection, derivativeBilSlots, TensorProduct.curry_apply]
  rfl

private theorem exp_hasDerivAt_zero {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (X : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
  simpa only [zero_smul, NormedSpace.exp_zero, one_mul] using
    hasDerivAt_exp_smul_const X (0 : ℝ)

private theorem action_skew (S : YMHSetting n 𝔤 V) (X : 𝔤) (u v : V) :
    inner ℝ (S.ρStar X u) v = -inner ℝ u (S.ρStar X v) := by
  let curve (w : V) (t : ℝ) := NormedSpace.exp (t • S.ρStar X) w
  have hcurve (w : V) : HasDerivAt (curve w) (S.ρStar X w) 0 :=
    (ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp_hasDerivAt 0
      (exp_hasDerivAt_zero (S.ρStar X))
  have hz (w : V) : curve w 0 = w := by simp [curve]
  have hinner (t : ℝ) : inner ℝ (curve u t) (curve v t) = inner ℝ u v := by
    obtain ⟨g, hg, he⟩ := (S.mem_range_ι (S.ι X)).mp ⟨X, rfl⟩ t
    rw [show curve u t = S.ρ ⟨g, hg⟩ u from
      DFunLike.congr_fun (S.ρ_exp X t ⟨g, hg⟩ he).symm u,
      show curve v t = S.ρ ⟨g, hg⟩ v from
        DFunLike.congr_fun (S.ρ_exp X t ⟨g, hg⟩ he).symm v]
    exact (S.ρ ⟨g, hg⟩).inner_map_map u v
  have hd := ((innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hcurve u)).clm_apply (hcurve v)
  change HasDerivAt (fun t => inner ℝ (curve u t) (curve v t))
    (inner ℝ (S.ρStar X u) (curve v 0) + inner ℝ (curve u 0) (S.ρStar X v)) 0 at hd
  rw [hz, hz, show (fun t => inner ℝ (curve u t) (curve v t)) =
    fun _ => inner ℝ u v from funext hinner] at hd
  exact eq_neg_of_add_eq_zero_left (hd.unique (hasDerivAt_const _ _))

private theorem bil_swap (S : YMHSetting n 𝔤 V) (u v : V) :
    bil S (u ⊗ₜ[ℝ] v) = -bil S (v ⊗ₜ[ℝ] u) := by
  apply ext_inner_right ℝ
  intro h
  rw [inner_neg_left, inner_bil, inner_bil, ← real_inner_comm u (S.ρStar h v)]
  exact action_skew S h v u

private theorem bracket_self (S : YMHSetting n 𝔤 V) (u : 𝔤) : S.bracket u u = 0 := by
  apply S.ι_injective
  rw [S.ι_bracket, sub_self, map_zero]

private theorem bracket_swap (S : YMHSetting n 𝔤 V) (u v : 𝔤) :
    S.bracket u v = -S.bracket v u := by
  apply S.ι_injective
  rw [map_neg, S.ι_bracket, S.ι_bracket, neg_sub]

private theorem bil_self (S : YMHSetting n 𝔤 V) (u : V) : bil S (u ⊗ₜ[ℝ] u) = 0 := by
  have h := bil_swap S u u
  have h' : (2 : ℝ) • bil S (u ⊗ₜ[ℝ] u) = 0 := by
    rw [two_smul, ← sub_neg_eq_add, ← h, sub_self]
  exact (smul_eq_zero.mp h').resolve_left two_ne_zero

/-- Internal. All three quadratic forcings have zero trace on every orthonormal basis. -/
theorem derivativeQ_trace (S : YMHSetting n 𝔤 V) (k : Fin 2) {a : Type*} [Fintype a]
    (e : OrthonormalBasis a ℝ Y) :
    (∑ i, derivativeConnQ S k (e i) (e i)) = 0 ∧
      (∑ i, derivativeHiggsCurrentQ S k (e i) (e i)) = 0 ∧
      (∑ i, derivativeMixedQ S k (e i) (e i)) = 0 := by
  classical
  let e₀ := (Pi.orthonormalBasis (fun _ : Fin 2 => stdOrthonormalBasis ℝ 𝔤)).prod
    (stdOrthonormalBasis ℝ V)
  have changeBasis (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) :
      (∑ i, Q (e i) (e i)) = ∑ i, Q (e₀ i) (e₀ i) := by
    simpa only [map_sum, TensorProduct.lift.tmul] using
      congrArg (TensorProduct.lift Q)
        ((InnerProductSpace.canonicalCovariantTensor_eq_sum Y e).symm.trans
          (InnerProductSpace.canonicalCovariantTensor_eq_sum Y e₀))
  have hconn (j : Fin 2) (b : Fin (Module.finrank ℝ 𝔤)) :
      (e₀ (Sum.inl ⟨j, b⟩)).fst =
        PiLp.single 2 j (stdOrthonormalBasis ℝ 𝔤 b) := by
    rw [show e₀ = _ from rfl, OrthonormalBasis.prod_apply]
    exact Pi.orthonormalBasis_apply _ _
  have hconnH (b : Fin (Module.finrank ℝ V)) : (e₀ (Sum.inr b)).fst = 0 := by
    rw [show e₀ = _ from rfl, OrthonormalBasis.prod_apply]
    rfl
  have hHiggsC (j : Fin 2) (b : Fin (Module.finrank ℝ 𝔤)) :
      (e₀ (Sum.inl ⟨j, b⟩)).snd = 0 := by
    rw [show e₀ = _ from rfl, OrthonormalBasis.prod_apply]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [changeBasis]
    apply Finset.sum_eq_zero
    intro i _
    rw [connQ_apply]
    suffices (fun l : Fin 2 =>
        (2 : ℝ) • S.bracket ((e₀ i).fst k) ((e₀ i).fst l) -
          if l = k then ∑ j : Fin 2, S.bracket ((e₀ i).fst j) ((e₀ i).fst j) else 0) =
        0 by rw [this]; exact map_zero yInl
    funext l
    rcases i with ⟨j, b⟩ | b
    · simp only [hconn, PiLp.single_apply, bracket_self, Finset.sum_const_zero, ite_self,
        sub_zero, Pi.zero_apply]
      split <;> split <;> simp [bracket_self]
    · simp [hconnH]
  · rw [changeBasis]
    apply Finset.sum_eq_zero
    intro i _
    rw [currentQ_apply]
    simp only [bil_self, ite_self]
    exact map_zero yInl
  · rw [changeBasis]
    apply Finset.sum_eq_zero
    intro i _
    rw [mixedQ_apply]
    rcases i with ⟨j, b⟩ | b
    · simp [hHiggsC]
    · simp [hconnH]

private theorem sandwich_mul {A : Type*} [Monoid A] {g h : A} (hgh : h * g = 1)
    (u v : A) : (g * u * h) * (g * v * h) = g * (u * v) * h := by
  calc
    _ = g * u * (h * g) * v * h := by simp only [mul_assoc]
    _ = _ := by rw [hgh, mul_one, mul_assoc g u v]

private noncomputable def gaugeConjugation (S : YMHSetting n 𝔤 V) (g : S.G) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun u := g.1.1 * u * (g⁻¹).1.1
  invFun u := (g⁻¹).1.1 * u * g.1.1
  left_inv u := by
    have h : (g⁻¹).1.1 * g.1.1 = 1 := congrArg Subtype.val (inv_mul_cancel g.1)
    change (g⁻¹).1.1 * (g.1.1 * u * (g⁻¹).1.1) * g.1.1 = u
    calc
      _ = ((g⁻¹).1.1 * g.1.1) * u * ((g⁻¹).1.1 * g.1.1) := by simp only [mul_assoc]
      _ = _ := by rw [h, one_mul, mul_one]
  right_inv u := by
    have h : g.1.1 * (g⁻¹).1.1 = 1 := congrArg Subtype.val (mul_inv_cancel g.1)
    change g.1.1 * ((g⁻¹).1.1 * u * g.1.1) * (g⁻¹).1.1 = u
    calc
      _ = (g.1.1 * (g⁻¹).1.1) * u * (g.1.1 * (g⁻¹).1.1) := by simp only [mul_assoc]
      _ = _ := by rw [h, one_mul, mul_one]
  map_add' := fun u v => by simp [mul_add, add_mul]
  map_smul' := fun r u => by simp
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

private theorem gaugeConjugation_exp (S : YMHSetting n 𝔤 V) (g : S.G)
    (u : Matrix (Fin n) (Fin n) ℝ) :
    gaugeConjugation S g (NormedSpace.exp u) = NormedSpace.exp (gaugeConjugation S g u) := by
  let C := gaugeConjugation S g
  have hmul (a b : Matrix (Fin n) (Fin n) ℝ) : C (a * b) = C a * C b :=
    (sandwich_mul (congrArg Subtype.val (inv_mul_cancel g.1)) a b).symm
  have hone : C 1 = 1 := by
    change g.1.1 * 1 * (g⁻¹).1.1 = _
    rw [mul_one]
    exact congrArg Subtype.val (mul_inv_cancel g.1)
  have hpow (k : ℕ) : C (u ^ k) = C u ^ k := by
    induction k with
    | zero => simpa only [pow_zero] using hone
    | succ k ih => rw [pow_succ, pow_succ, hmul, ih]
  change C (NormedSpace.exp u) = NormedSpace.exp (C u)
  rw [NormedSpace.exp_eq_tsum ℝ, C.map_tsum]
  simp only [map_smul, hpow]

private theorem adjoint_exists (S : YMHSetting n 𝔤 V) (g : S.G) (u : 𝔤) :
    ∃ v, IsAdRelated S g u v := by
  have h : gaugeConjugation S g (S.ι u) ∈ LinearMap.range S.ι := by
    apply (S.mem_range_ι _).mpr
    intro t
    obtain ⟨j, hj, he⟩ := (S.mem_range_ι (S.ι u)).mp ⟨u, rfl⟩ t
    let k : S.G := g * ⟨j, hj⟩ * g⁻¹
    refine ⟨k.1, k.2, ?_⟩
    change gaugeConjugation S g j.1 = _
    rw [he, gaugeConjugation_exp, map_smul]
  exact h

private theorem bracket_related (S : YMHSetting n 𝔤 V) (g : S.G) {u u' v v' : 𝔤}
    (hu : IsAdRelated S g u u') (hv : IsAdRelated S g v v') :
    IsAdRelated S g (S.bracket u v) (S.bracket u' v') := by
  change S.ι (S.bracket u' v') = gaugeConjugation S g (S.ι (S.bracket u v))
  rw [S.ι_bracket, S.ι_bracket, map_sub]
  unfold IsAdRelated at hu hv
  rw [hu, hv]
  congr 1 <;> exact sandwich_mul (congrArg Subtype.val (inv_mul_cancel g.1)) _ _

private theorem action_related (S : YMHSetting n 𝔤 V) (g : S.G) {u u' : 𝔤}
    (hu : IsAdRelated S g u u') (v : V) :
    S.ρStar u' (S.ρ g v) = S.ρ g (S.ρStar u v) := by
  let A : V →L[ℝ] V := S.ρ g
  let B : V →L[ℝ] V := S.ρ g⁻¹
  have hcurve : (fun t : ℝ => NormedSpace.exp (t • S.ρStar u')) =
      fun t => A * NormedSpace.exp (t • S.ρStar u) * B := by
    funext t
    obtain ⟨j, hj, he⟩ := (S.mem_range_ι (S.ι u)).mp ⟨u, rfl⟩ t
    let k : S.G := g * ⟨j, hj⟩ * g⁻¹
    have hk : k.1.1 = NormedSpace.exp (t • S.ι u') := by
      change gaugeConjugation S g j.1 = _
      rw [he, gaugeConjugation_exp, map_smul]
      exact congrArg (fun x => NormedSpace.exp (t • x)) hu.symm
    rw [← S.ρ_exp u' t k hk, ← S.ρ_exp u t ⟨j, hj⟩ he]
    change (S.ρ (g * ⟨j, hj⟩ * g⁻¹) : V →L[ℝ] V) = _
    simp only [map_mul]
    exact ContinuousLinearMap.ext fun _ => rfl
  have hd := exp_hasDerivAt_zero (S.ρStar u')
  rw [hcurve] at hd
  have haction : S.ρStar u' = A * S.ρStar u * B :=
    hd.unique (((exp_hasDerivAt_zero (S.ρStar u)).const_mul A).mul_const B)
  have hinv : S.ρ g⁻¹ (S.ρ g v) = v := by
    change (S.ρ g⁻¹ * S.ρ g) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  rw [haction]
  change S.ρ g (S.ρStar u (S.ρ g⁻¹ (S.ρ g v))) = _
  rw [hinv]

private theorem bil_related (S : YMHSetting n 𝔤 V) (g : S.G) (u v : V) :
    IsAdRelated S g (bil S (u ⊗ₜ[ℝ] v)) (bil S (S.ρ g u ⊗ₜ[ℝ] S.ρ g v)) := by
  obtain ⟨z, hz⟩ := adjoint_exists S g (bil S (u ⊗ₜ[ℝ] v))
  suffices bil S (S.ρ g u ⊗ₜ[ℝ] S.ρ g v) = z by rwa [this]
  apply ext_inner_right ℝ
  intro h
  obtain ⟨h', hh'⟩ := adjoint_exists S g⁻¹ h
  have hh : IsAdRelated S g h' h := by
    change S.ι h = gaugeConjugation S g (S.ι h')
    change S.ι h' = (gaugeConjugation S g).symm (S.ι h) at hh'
    rw [hh', ContinuousLinearEquiv.apply_symm_apply]
  rw [inner_bil, action_related S g hh, (S.ρ g).inner_map_map, ← inner_bil]
  exact (S.inner_Ad g.1 g.2 _ _ _ _ hz hh).symm

/-- Internal. Each of the three directional forcings is gauge equivariant. -/
theorem derivativeQ_equivariant (S : YMHSetting n 𝔤 V) (k : Fin 2) :
    IsYEquivariant S (derivativeConnQ S k) ∧
      IsYEquivariant S (derivativeHiggsCurrentQ S k) ∧
      IsYEquivariant S (derivativeMixedQ S k) := by
  have linear (g : S.G) (z z' : 𝔤) :
      IsAdRelated S g z z' ↔ S.ι z' = gaugeConjugation S g (S.ι z) := Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  · intro g u u' v v' hu hv
    rw [connQ_apply, connQ_apply]
    constructor
    · intro i
      have h (a b : Fin 2) := (linear g _ _).mp (bracket_related S g (hu.1 a) (hv.1 b))
      rw [linear]
      change S.ι ((2 : ℝ) • S.bracket (u'.fst k) (v'.fst i) -
          (if i = k then ∑ j : Fin 2, S.bracket (u'.fst j) (v'.fst j) else 0)) = _
      change _ = gaugeConjugation S g (S.ι ((2 : ℝ) • S.bracket (u.fst k) (v.fst i) -
        (if i = k then ∑ j : Fin 2, S.bracket (u.fst j) (v.fst j) else 0)))
      by_cases hi : i = k <;> simp [hi, h]
    · change (0 : V) = S.ρ g 0
      rw [map_zero]
  · intro g u u' v v' hu hv
    rw [currentQ_apply, currentQ_apply]
    constructor
    · intro i
      change IsAdRelated S g (if i = k then bil S (u.snd ⊗ₜ[ℝ] v.snd) else 0)
        (if i = k then bil S (u'.snd ⊗ₜ[ℝ] v'.snd) else 0)
      by_cases hi : i = k
      · simpa only [hi, ite_true, hu.2, hv.2] using bil_related S g u.snd v.snd
      · simp [hi, IsAdRelated]
    · change (0 : V) = S.ρ g 0
      rw [map_zero]
  · intro g u u' v v' hu hv
    rw [mixedQ_apply, mixedQ_apply]
    constructor
    · intro i
      change IsAdRelated S g (0 : 𝔤) 0
      simp [IsAdRelated]
    · change (2 : ℝ) • S.ρStar (u'.fst k) v'.snd =
        S.ρ g ((2 : ℝ) • S.ρStar (u.fst k) v.snd)
      rw [hv.2, action_related S g (hu.1 k), map_smul]

private noncomputable def sectorBasis :
    OrthonormalBasis
      (((_ : Fin 2) × Fin (Module.finrank ℝ 𝔤)) ⊕ Fin (Module.finrank ℝ V)) ℝ Y :=
  (Pi.orthonormalBasis (fun _ : Fin 2 => stdOrthonormalBasis ℝ 𝔤)).prod
    (stdOrthonormalBasis ℝ V)

private theorem diagonal_sectorBasis (Q : Y →ₗ[ℝ] Y →ₗ[ℝ] Y) (u : Y) :
    derivativeDiagonal Q u = ∑ a, Q u (sectorBasis a) ⊗ₜ[ℝ] sectorBasis a := by
  simpa only [derivativeDiagonal, map_sum, TensorProduct.map_tmul, LinearMap.id_apply] using
    congrArg (TensorProduct.map (Q u) (LinearMap.id : Y →ₗ[ℝ] Y))
      ((InnerProductSpace.canonicalCovariantTensor_eq_sum Y (stdOrthonormalBasis ℝ Y)).symm.trans
        (InnerProductSpace.canonicalCovariantTensor_eq_sum Y sectorBasis))

private theorem sectorBasis_conn (j i : Fin 2) (a : Fin (Module.finrank ℝ 𝔤)) :
    ((sectorBasis (V := V) (Sum.inl ⟨j, a⟩)).fst i) =
      if i = j then stdOrthonormalBasis ℝ 𝔤 a else 0 := by
  rw [sectorBasis, OrthonormalBasis.prod_apply, Sum.elim_inl, Function.comp_apply,
    Function.comp_apply, Pi.orthonormalBasis_apply]
  exact PiLp.single_apply 2 𝔤 j _ i

private theorem sectorBasis_connHiggs (i : Fin 2) (a : Fin (Module.finrank ℝ V)) :
    (sectorBasis (𝔤 := 𝔤) (Sum.inr a)).fst i = 0 := by
  rw [sectorBasis, OrthonormalBasis.prod_apply]
  rfl

private theorem sectorBasis_higgsConn (a : (_ : Fin 2) × Fin (Module.finrank ℝ 𝔤)) :
    (sectorBasis (V := V) (Sum.inl a)).snd = 0 := by
  rw [sectorBasis, OrthonormalBasis.prod_apply]
  rfl

private theorem sectorBasis_higgs (a : Fin (Module.finrank ℝ V)) :
    (sectorBasis (𝔤 := 𝔤) (Sum.inr a)).snd = stdOrthonormalBasis ℝ V a := by
  rw [sectorBasis, OrthonormalBasis.prod_apply]
  rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
@[local simp] private theorem inl_conn (u : Conn) : (yInl (V := V) u).fst = u := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
@[local simp] private theorem inl_higgs (u : Conn) : (yInl (V := V) u).snd = 0 := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
@[local simp] private theorem inr_conn (u : V) (i : Fin 2) :
    (yInr (𝔤 := 𝔤) u).fst i = 0 := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
@[local simp] private theorem inr_higgs (u : V) : (yInr (𝔤 := 𝔤) u).snd = u := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
@[local simp] private theorem inr_fst (u : V) : (yInr (𝔤 := 𝔤) u).fst = 0 := rfl

private theorem bracket_double (S : YMHSetting n 𝔤 V) (u e : 𝔤) :
    S.bracket (S.bracket u e) e = S.bracket e (S.bracket e u) := by
  rw [bracket_swap S (S.bracket u e) e, bracket_swap S u e, map_neg, neg_neg]

private theorem current_action_sum (S : YMHSetting n 𝔤 V) (u : V) :
    (∑ a, S.ρStar (bil S (u ⊗ₜ[ℝ] stdOrthonormalBasis ℝ V a))
        (stdOrthonormalBasis ℝ V a)) = -casimirVG S (stdOrthonormalBasis ℝ 𝔤) u := by
  let e := stdOrthonormalBasis ℝ 𝔤
  let f := stdOrthonormalBasis ℝ V
  have hB (b : Fin (Module.finrank ℝ V)) :
      bil S (f b ⊗ₜ[ℝ] u) = ∑ a, inner ℝ (f b) (S.ρStar (e a) u) • e a := by
    conv_lhs => rw [← e.sum_repr' (bil S (f b ⊗ₜ[ℝ] u))]
    exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm, inner_bil]
  change (∑ b, S.ρStar (bil S (u ⊗ₜ[ℝ] f b)) (f b)) = -casimirVG S e u
  simp only [bil_swap S u, map_neg, neg_apply, Finset.sum_neg_distrib,
    neg_inj, hB, map_sum, map_smul, sum_apply, smul_apply]
  rw [Finset.sum_comm]
  simp only [casimirVG, LinearMap.sum_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [← f.sum_repr' (S.ρStar (e a) u)]
  simp only [map_sum, map_smul]

private theorem connDiagonal (S : YMHSetting n 𝔤 V) (u : Y) (i : Fin 2) :
    (∑ k, derivativeBracketProjection S k (derivativeDiagonal (derivativeConnQ S k) u)) i =
      (-4 : ℝ) • casimirGG S (stdOrthonormalBasis ℝ 𝔤) (u.fst i) := by
  -- Compute the coefficient on the two connection copies for each fixed Lie basis vector.
  have h (a : Fin (Module.finrank ℝ 𝔤)) :
      (∑ j : Fin 2, ∑ k : Fin 2,
        derivativeBracketProjection S k
          (derivativeConnQ S k u (sectorBasis (Sum.inl ⟨j, a⟩)) ⊗ₜ[ℝ]
            sectorBasis (Sum.inl ⟨j, a⟩)) i) =
        (-4 : ℝ) • S.bracket (stdOrthonormalBasis ℝ 𝔤 a)
          (S.bracket (stdOrthonormalBasis ℝ 𝔤 a) (u.fst i)) := by
    fin_cases i <;>
      simp [Fin.sum_univ_two, bracketProjection_tmul, connQ_apply, sectorBasis_conn,
        two_smul, map_sub, bracket_double, show (-4 : ℝ) = -(2 + 2) by norm_num,
        add_smul, neg_smul]
  simp only [diagonal_sectorBasis, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_comm, Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_comm]
  simp only [h, ← Finset.smul_sum]
  simp [bracketProjection_tmul, sectorBasis_connHiggs, casimirGG]

private theorem currentBracketDiagonal (S : YMHSetting n 𝔤 V) (u : Y) :
    (∑ k, derivativeBracketProjection S k
        (derivativeDiagonal (derivativeHiggsCurrentQ S k) u)) = 0 := by
  apply PiLp.ext
  intro i
  simp only [diagonal_sectorBasis, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_comm, Fintype.sum_sum_type]
  simp [bracketProjection_tmul, currentQ_apply, sectorBasis_higgsConn, sectorBasis_connHiggs]

private theorem mixedDiagonal (S : YMHSetting n 𝔤 V) (u : Y) (l : Fin 2) :
    derivativeMixedProjection S (derivativeDiagonal (derivativeMixedQ S l) u) =
      (-2 : ℝ) • casimirGV S (stdOrthonormalBasis ℝ V) (u.fst l) := by
  simp only [diagonal_sectorBasis, Fintype.sum_sum_type]
  simp [mixedProjection_tmul, mixedQ_apply, sectorBasis_higgsConn, sectorBasis_higgs,
    ← TensorProduct.smul_tmul', bil_swap S (S.ρStar (u.fst l) _), casimirGV, Finset.smul_sum,
    neg_smul, smul_neg, Finset.sum_neg_distrib]

private theorem connHiggsDiagonal (S : YMHSetting n 𝔤 V) (u : Y) :
    (∑ k, derivativeActionProjection S k (derivativeDiagonal (derivativeConnQ S k) u)) = 0 := by
  simp only [diagonal_sectorBasis, map_sum]
  rw [Finset.sum_comm, Fintype.sum_sum_type]
  simp [actionProjection_tmul, connQ_apply, sectorBasis_higgsConn, sectorBasis_connHiggs]

private theorem currentHiggsDiagonal (S : YMHSetting n 𝔤 V) (u : Y) :
    (∑ k, derivativeActionProjection S k
        (derivativeDiagonal (derivativeHiggsCurrentQ S k) u)) =
      (-2 : ℝ) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) u.snd := by
  simp [diagonal_sectorBasis, map_sum, Fintype.sum_sum_type, actionProjection_tmul,
    currentQ_apply, sectorBasis_higgsConn, sectorBasis_higgs, current_action_sum,
    neg_smul, two_smul]

private theorem divDiagonal (S : YMHSetting n 𝔤 V) (u : Y) :
    (∑ k, derivativeActionProjection S k
      (TensorProduct.comm ℝ Y Y (derivativeDiagonal (derivativeMixedQ S k) u))) = 0 := by
  simp only [diagonal_sectorBasis, map_sum]
  rw [Finset.sum_comm, Fintype.sum_sum_type]
  simp [TensorProduct.comm_tmul, actionProjection_tmul, mixedQ_apply, sectorBasis_higgsConn,
    sectorBasis_connHiggs]

/-- Internal. The six projected diagonal subtractions, in frozen field order. -/
theorem derivativeEntry_counterterms (S : YMHSetting n 𝔤 V) (b : ℝ) (u : Y) :
    let d := fun Q k => (b / 4) • derivativeDiagonal (Q S k) u
    (-(∑ k, derivativeBracketProjection S k (d derivativeConnQ k))) =
        b • WithLp.toLp 2 (fun i : Fin 2 => casimirGG S (stdOrthonormalBasis ℝ 𝔤) (u.fst i)) ∧
      (-(∑ k, derivativeBracketProjection S k (d derivativeHiggsCurrentQ k))) = 0 ∧
      (∀ i : Fin 2, -derivativeMixedProjection S (d derivativeMixedQ i) =
        (b / 2) • casimirGV S (stdOrthonormalBasis ℝ V) (u.fst i)) ∧
      (-(∑ k, derivativeActionProjection S k (d derivativeConnQ k))) = 0 ∧
      (-(∑ k, derivativeActionProjection S k (d derivativeHiggsCurrentQ k))) =
        (b / 2) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) u.snd ∧
      (-(∑ k, derivativeActionProjection S k
        (TensorProduct.comm ℝ Y Y (d derivativeMixedQ k)))) = 0 := by
  dsimp only
  simp only [map_smul, ← Finset.smul_sum, currentBracketDiagonal, connHiggsDiagonal,
    currentHiggsDiagonal, divDiagonal, mixedDiagonal, smul_zero, neg_zero, true_and, smul_smul,
    ← neg_smul]
  have h₂ : -(b / 4 * -2) = b / 2 := by ring
  rw [h₂]
  refine ⟨?_, fun _ => rfl, rfl, trivial⟩
  apply PiLp.ext
  intro i
  change (-(b / 4)) •
      (∑ k, derivativeBracketProjection S k (derivativeDiagonal (derivativeConnQ S k) u)) i =
    b • casimirGG S (stdOrthonormalBasis ℝ 𝔤) (u.fst i)
  rw [connDiagonal, smul_smul, show -(b / 4) * -4 = b by ring]

section Blocks

variable {S : YMHSetting n 𝔤 V} {χ : ℝ → ℝ} {Ω : Type*} [MeasurableSpace Ω]

private abbrev Resonance (T θ : ℝ) :=
  {v : ℕ × ℕ // lowDyadicScale T ≤ (2 : ℝ) ^ v.1 ∧ lowDyadicScale T ≤ (2 : ℝ) ^ v.2 ∧
    ¬ (2 : ℝ) ^ v.1 ≤ ((2 : ℝ) ^ v.2) ^ (1 - θ) ∧
    ¬ (2 : ℝ) ^ v.2 ≤ ((2 : ℝ) ^ v.1) ^ (1 - θ)}

private def swapResonance (T θ : ℝ) : Resonance T θ ≃ Resonance T θ where
  toFun v := ⟨v.1.swap, v.2.2.1, v.2.1, v.2.2.2.2, v.2.2.2.1⟩
  invFun v := ⟨v.1.swap, v.2.2.1, v.2.1, v.2.2.2.2, v.2.2.2.1⟩
  left_inv v := Subtype.ext (Prod.swap_swap v.1)
  right_inv v := Subtype.ext (Prod.swap_swap v.1)

private theorem resonance_bound {T θ : ℝ} {J : ℕ} (hθ : θ ≤ 1 / 2)
    (v : Resonance T θ) (hv : v.1.2 ≤ J) : v.1.1 ≤ 2 * J := by
  have h := lt_of_not_ge v.property.2.2.2
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast] at h
  have hh := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h
  have ha : (0 : ℝ) ≤ v.1.1 := Nat.cast_nonneg _
  have hb : (v.1.2 : ℝ) ≤ J := by exact_mod_cast hv
  have hJ : (v.1.1 : ℝ) ≤ 2 * J := by nlinarith
  exact_mod_cast hJ

private noncomputable def resonanceFinset (T θ : ℝ) (J : ℕ) : Finset (Resonance T θ) :=
  ((Finset.range (2 * J + 1)) ×ˢ (Finset.range (J + 1))).preimage Subtype.val
    Subtype.val_injective.injOn

private theorem resonance_right_gt {T θ : ℝ} {J : ℕ} (hθ : θ ≤ 1 / 2)
    (v : Resonance T θ) (hv : v ∉ resonanceFinset T θ J) : J < v.1.2 := by
  classical
  by_contra! h
  exact hv (by
    simp [resonanceFinset, Nat.lt_succ_of_le (resonance_bound hθ v h), Nat.lt_succ_of_le h])

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem project_resonance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T θ : ℝ} {J : ℕ} (hθ : θ ≤ 1 / 2) (F : Fin 2 → ℕ → Y)
    (G : ℕ → Y) (hG : ∀ j, J < j → G j = 0) (P : Y₂ →ₗ[ℝ] E) :
    P (∑ k, ∑' v : Resonance T θ, F k v.1.1 ⊗ₜ[ℝ] G v.1.2) =
      ∑' v : Resonance T θ, P ((∑ k, F k v.1.1) ⊗ₜ[ℝ] G v.1.2) := by
  classical
  let r := resonanceFinset T θ J
  have hz (v : Resonance T θ) (hv : v ∉ r) : G v.1.2 = 0 :=
    hG _ (resonance_right_gt hθ v hv)
  have hleft (k : Fin 2) : (∑' v : Resonance T θ, F k v.1.1 ⊗ₜ[ℝ] G v.1.2) =
      ∑ v ∈ r, F k v.1.1 ⊗ₜ[ℝ] G v.1.2 :=
    tsum_eq_sum fun v hv => by rw [hz v hv, TensorProduct.tmul_zero]
  rw [tsum_eq_sum (s := r) (fun v hv => by rw [hz v hv, TensorProduct.tmul_zero, map_zero])]
  simp only [hleft, map_sum, TensorProduct.sum_tmul]
  exact Finset.sum_comm

private theorem covD_components (S : YMHSetting n 𝔤 V) (B : Torus2 → Conn)
    (a : Torus2 → Conn) (h : Torus2 → V) (l : Fin 2) (x : Torus2)
    (hd : DifferentiableAt ℝ (fun r : ℝ =>
      yInl (a (x + Pi.single l (r : AddCircle (2 * Real.pi)))) +
        yInr (h (x + Pi.single l (r : AddCircle (2 * Real.pi))))) 0) :
    covD (yAct S) B l (fun y => yInl (a y) + yInr (h y)) x =
      yInl (covD (oneFormAct S.bracket) B l a x) +
        yInr (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B l h x) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · let L := derivativeConnSlot (𝔤 := 𝔤) (V := V)
    have hL (y : Torus2) : L (yInl (a y) + yInr (h y)) = a y := by
      rw [map_add]
      exact add_zero _
    have hc := (L.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
    change deriv (fun r : ℝ =>
      L (yInl (a (x + Pi.single l ↑r)) + yInr (h (x + Pi.single l ↑r)))) 0 =
      L (torusPartial l (fun y => yInl (a y) + yInr (h y)) x) at hc
    simp only [hL] at hc
    change torusPartial l a x = _ at hc
    change L (covD (yAct S) B l _ x) =
      L (yInl (covD (oneFormAct S.bracket) B l a x) +
        yInr (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B l h x))
    rw [map_add]
    change L (covD (yAct S) B l _ x) = covD (oneFormAct S.bracket) B l a x + 0
    rw [add_zero, covD, covD, map_add, ← hc]
    congr 1
    apply PiLp.ext
    intro j
    change S.bracket (B x l) (L (yInl (a x) + yInr (h x)) j) = _
    rw [hL]
    rfl
  · let L := derivativeHiggsSlot (𝔤 := 𝔤) (V := V)
    have hL (y : Torus2) : L (yInl (a y) + yInr (h y)) = h y := by
      rw [map_add]
      exact zero_add _
    have hc := (L.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt).deriv
    change deriv (fun r : ℝ =>
      L (yInl (a (x + Pi.single l ↑r)) + yInr (h (x + Pi.single l ↑r)))) 0 =
      L (torusPartial l (fun y => yInl (a y) + yInr (h y)) x) at hc
    simp only [hL] at hc
    change torusPartial l h x = _ at hc
    change L (covD (yAct S) B l _ x) =
      L (yInl (covD (oneFormAct S.bracket) B l a x) +
        yInr (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B l h x))
    rw [map_add]
    change L (covD (yAct S) B l _ x) =
      0 + covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) B l h x
    rw [zero_add, covD, covD, map_add, ← hc]
    congr 1
    change S.ρStar (B x l) (L (yInl (a x) + yInr (h x))) = _
    rw [hL]
    rfl

private theorem sum_connQ (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ k, derivativeConnQ S k u (v k)) =
      yInl (WithLp.toLp 2 fun i : Fin 2 => ∑ k : Fin 2,
        ((2 : ℝ) • S.bracket (u.fst k) ((v k).fst i) -
          S.bracket (u.fst k) ((v i).fst k))) := by
  simp only [connQ_apply, ← map_sum, ← WithLp.toLp_sum]
  congr 2
  funext i
  fin_cases i <;> simp [Fin.sum_univ_two]

private theorem sum_currentQ (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ k, derivativeHiggsCurrentQ S k u (v k)) =
      yInl (WithLp.toLp 2 fun i : Fin 2 => bil S (u.snd ⊗ₜ[ℝ] (v i).snd)) := by
  simp only [currentQ_apply, ← map_sum, ← WithLp.toLp_sum]
  congr 2
  funext i
  fin_cases i <;> simp

private theorem sum_mixedQ (S : YMHSetting n 𝔤 V) (u : Y) (v : Fin 2 → Y) :
    (∑ k, derivativeMixedQ S k u (v k)) =
      yInr ((2 : ℝ) • ∑ k, S.ρStar (u.fst k) (v k).snd) := by
  simp only [mixedQ_apply, Finset.smul_sum, map_sum]

private theorem dyadicDuhamel_sumQ (I : Inputs S χ Ω) (ω : Ω) (m j : ℕ)
    (t : ℝ) (x : Torus2) (Q : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (h : ∀ k, IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) t x z.1 z.2
        (Q k (I.L ω m z.1 z.2) (covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2)))
        (Ioo 0 t ×ˢ univ)) :
    (∑ k, dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
      (fun s y => Q k (I.L ω m s y) (covD (yAct S) (I.B s) k (I.L ω m s) y)) t x) =
        dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
          (fun s y => ∑ k, Q k (I.L ω m s y) (covD (yAct S) (I.B s) k (I.L ω m s) y)) t x := by
  simp only [dyadicDuhamel, map_sum]
  exact (integral_finsetSum Finset.univ fun k _ => h k).symm

private theorem duhamel_inl (I : Inputs S χ Ω) (j : ℕ) (t : ℝ) (x : Torus2)
    (f : ℝ → Torus2 → Conn) :
    dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) (fun s y => yInl (f s y)) t x =
      yInl (dyadicDuhamel I.q χ ((2 : ℝ) ^ j) f t x) := by
  simp only [dyadicDuhamel]
  let L := yInl (𝔤 := 𝔤) (V := V)
  obtain ⟨K, _, hn⟩ := L.toLinearMap.injective_iff_antilipschitz.mp
    (show Function.Injective L from fun _ _ he => congrArg WithLp.fst he)
  rw [← L.integral_comp_comm' hn (fun z : ℝ × Torus2 =>
    dyadicKernel I.q χ ((2 : ℝ) ^ j) t x z.1 z.2 (f z.1 z.2))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [L, dyadicKernel, yKernel, yEndSum]

private theorem duhamel_inr (I : Inputs S χ Ω) (j : ℕ) (t : ℝ) (x : Torus2)
    (f : ℝ → Torus2 → V) :
    dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) (fun s y => yInr (f s y)) t x =
      yInr (dyadicDuhamel I.p χ ((2 : ℝ) ^ j) f t x) := by
  simp only [dyadicDuhamel]
  let L := yInr (𝔤 := 𝔤) (V := V)
  obtain ⟨K, _, hn⟩ := L.toLinearMap.injective_iff_antilipschitz.mp
    (show Function.Injective L from fun _ _ he => congrArg WithLp.snd he)
  rw [← L.integral_comp_comm' hn (fun z : ℝ × Torus2 =>
    dyadicKernel I.p χ ((2 : ℝ) ^ j) t x z.1 z.2 (f z.1 z.2))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    apply WithLp.ofLp_injective 2
    apply Prod.ext <;> simp [L, dyadicKernel, yKernel, yEndSum]

private theorem bracket_resonance {T θ : ℝ} {J : ℕ} (hθ : θ ≤ 1 / 2)
    (S : YMHSetting n 𝔤 V) (F : ℕ → Conn) (G : Fin 2 → ℕ → Conn)
    (hG : ∀ l j, J < j → G l j = 0) (i : Fin 2) :
    (∑ l, ∑' v : Resonance T θ, derivativeBracketProjection S l
      (yInl (F v.1.1) ⊗ₜ[ℝ] yInl (V := V) (G l v.1.2))) i =
    (2 : ℝ) • ∑ l : Fin 2, ∑' v : Resonance T θ,
      (S.bracket (F v.1.1 l) (G l v.1.2 i - G i v.1.2 l) +
        S.bracket (F v.1.1 i) (G l v.1.2 l)) := by
  classical
  let r := resonanceFinset T θ J
  have hl (l : Fin 2) :
      (∑' v : Resonance T θ, derivativeBracketProjection S l
        (yInl (F v.1.1) ⊗ₜ[ℝ] yInl (V := V) (G l v.1.2))) =
      ∑ v ∈ r, derivativeBracketProjection S l
        (yInl (F v.1.1) ⊗ₜ[ℝ] yInl (V := V) (G l v.1.2)) :=
    tsum_eq_sum fun v hv => by simp [hG l _ (resonance_right_gt hθ v hv)]
  have hr (l : Fin 2) :
      (∑' v : Resonance T θ, (S.bracket (F v.1.1 l) (G l v.1.2 i - G i v.1.2 l) +
        S.bracket (F v.1.1 i) (G l v.1.2 l))) =
      ∑ v ∈ r, (S.bracket (F v.1.1 l) (G l v.1.2 i - G i v.1.2 l) +
        S.bracket (F v.1.1 i) (G l v.1.2 l)) :=
    tsum_eq_sum fun v hv => by simp [hG _ _ (resonance_right_gt hθ v hv)]
  simp only [hl, hr, WithLp.ofLp_sum, Finset.sum_apply, bracketProjection_tmul, inl_conn]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := r), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro v _
  fin_cases i <;> simp [Fin.sum_univ_two, map_sub, two_smul] <;> abel

private theorem capped_linear_sum (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω) (m : ℕ)
    (t : ℝ) (x : Torus2) :
    I.L ω m t x = ∑ j ∈ cappedScales I.T (m + 1), (I.D ϰ ω m).ansatz.linear j t x := by
  unfold Inputs.L cutoffLinearSum linSum
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m + 1 :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  simp [Inputs.D, makeEnhancedData, EnhancedAnsatz.linear, cutoffEnhancedAnsatz, hj']

private theorem project_derivativeTriple {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω) (m : ℕ) (t : ℝ) (x : Torus2)
    (hθ : thetaOf ϰ ≤ 1 / 2) (Q : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (L : ℕ → Y) (l : Fin 2) (P : Y₂ →ₗ[ℝ] E)
    (hcap : ∀ j, m + 1 < j →
      covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x = 0)
    (hi : ∀ (j : ℕ) (k : Fin 2), IntegrableOn (fun z : ℝ × Torus2 =>
      dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) t x z.1 z.2
        (Q k (I.L ω m z.1 z.2) (covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2)))
        (Ioo 0 t ×ˢ univ))
    (hL : ∀ j, dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
      (fun s y => ∑ k, Q k (I.L ω m s y) (covD (yAct S) (I.B s) k (I.L ω m s) y)) t x =
      L j) :
    P (∑ k, derivativeTriple I ϰ (Q k) k l m ω ω ω t x) =
      ∑' v : Resonance I.T (thetaOf ϰ), P (L v.1.1 ⊗ₜ[ℝ]
        covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear v.1.2 t) x) := by
  let F (k : Fin 2) (j : ℕ) := dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j)
    (fun s y => Q k (I.L ω m s y) (covD (yAct S) (I.B s) k (I.L ω m s) y)) t x
  let G (j : ℕ) := covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x
  change P (∑ k, ∑' v : Resonance I.T (thetaOf ϰ), F k v.1.1 ⊗ₜ[ℝ] G v.1.2) =
    ∑' v : Resonance I.T (thetaOf ϰ), P (L v.1.1 ⊗ₜ[ℝ] G v.1.2)
  have hF (j : ℕ) : (∑ k, F k j) = L j :=
    (dyadicDuhamel_sumQ I ω m j t x Q (hi j)).trans (hL j)
  rw [project_resonance hθ F G hcap P]
  simp only [hF]

/-- Internal. The six frozen derivative entries are projections of the diagonal derivative
triples with their Casimir corrections. The premises give the pointwise domain of the derivative
and the Duhamel integrals used to split the forcings. -/
theorem derivativeEntry_decomposition (I : Inputs S χ Ω) (ϰ : ℝ) (ω : Ω) (m : ℕ)
    (t : ℝ) (x : Torus2) (hθ : thetaOf ϰ ≤ 1 / 2)
    (hd : ∀ (j : ℕ) (l : Fin 2), DifferentiableAt ℝ (fun r : ℝ =>
      (I.D ϰ ω m).ansatz.linear j t (x + Pi.single l (r : AddCircle (2 * Real.pi)))) 0)
    (hi : ∀ (Q : Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y),
      Q ∈ ({derivativeConnQ S, derivativeHiggsCurrentQ S, derivativeMixedQ S} :
        Set (Fin 2 → Y →ₗ[ℝ] Y →ₗ[ℝ] Y)) →
      ∀ (j : ℕ) (k : Fin 2), IntegrableOn (fun z : ℝ × Torus2 =>
        dyadicKernel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) t x z.1 z.2
          (Q k (I.L ω m z.1 z.2) (covD (yAct S) (I.B z.1) k (I.L ω m z.1) z.2)))
          (Ioo 0 t ×ˢ univ)) :
    let d := (I.D ϰ ω m).derivative
    let b := sigmaSq I.ρ (((2 : ℝ) ^ m)⁻¹) + cRho I.ρ (((2 : ℝ) ^ m)⁻¹)
    let u := I.L ω m t x
    let X := fun Q l => ∑ k, derivativeTriple I ϰ (Q S k) k l m ω ω ω t x
    d.connBracket t x = (∑ l, derivativeBracketProjection S l (X derivativeConnQ l)) +
        b • WithLp.toLp 2 (fun i : Fin 2 => casimirGG S (stdOrthonormalBasis ℝ 𝔤) (u.fst i)) ∧
      d.higgsCurrentBracket t x =
        ∑ l, derivativeBracketProjection S l (X derivativeHiggsCurrentQ l) ∧
      (∀ l : Fin 2, d.mixedCurrent t x l = derivativeMixedProjection S (X derivativeMixedQ l) +
        (b / 2) • casimirGV S (stdOrthonormalBasis ℝ V) (u.fst l)) ∧
      d.connHiggs t x = ∑ l, derivativeActionProjection S l (X derivativeConnQ l) ∧
      d.higgsCurrentHiggs t x =
        (∑ l, derivativeActionProjection S l (X derivativeHiggsCurrentQ l)) +
          (b / 2) • casimirVG S (stdOrthonormalBasis ℝ 𝔤) u.snd ∧
      d.divConnMixed t x = ∑ l, derivativeActionProjection S l
        (TensorProduct.comm ℝ Y Y (X derivativeMixedQ l)) := by
  dsimp only
  let A := (I.D ϰ ω m).ansatz
  let c := fun l j => covD (oneFormAct S.bracket) (I.B t) l (A.linearConn j t) x
  let h := fun l j => covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (I.B t) l
    (A.linearHiggs j t) x
  let D := fun l j => covD (yAct S) (I.B t) l (A.linear j t) x
  let R := Resonance I.T (thetaOf ϰ)
  have hD (l : Fin 2) (j : ℕ) : D l j = yInl (c l j) + yInr (h l j) :=
    covD_components S (I.B t) _ _ l x (hd j l)
  have hA (j : ℕ) (hj : m + 1 < j) :
      A.linearConn j = 0 ∧ A.linearHiggs j = 0 := by
    simp [A, Inputs.D, makeEnhancedData, not_le_of_gt hj]
  have hc (l : Fin 2) (j : ℕ) (hj : m + 1 < j) : c l j = 0 := by
    simp [c, (hA j hj).1, covD, torusPartial]
  have hh (l : Fin 2) (j : ℕ) (hj : m + 1 < j) : h l j = 0 := by
    simp [h, (hA j hj).2, covD, torusPartial]
  have hC (i : Fin 2) :
      (I.L ω m t x).fst i = ∑ j ∈ cappedScales I.T (m + 1), A.linearConn j t x i := by
    rw [capped_linear_sum I ϰ]
    change derivativeCoordinate i (∑ j ∈ _, A.linear j t x) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change A.linearConn j t x i + 0 = _
    exact add_zero _
  have hH : (I.L ω m t x).snd = ∑ j ∈ cappedScales I.T (m + 1), A.linearHiggs j t x := by
    rw [capped_linear_sum I ϰ]
    change derivativeHiggsSlot (∑ j ∈ _, A.linear j t x) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    change 0 + A.linearHiggs j t x = _
    exact zero_add _
  have hcap (l : Fin 2) (j : ℕ) (hj : m + 1 < j) : D l j = 0 := by
    simp [hD, hc l j hj, hh l j hj]
  have fConn (j : ℕ) :
      dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) (fun s y => ∑ k,
        derivativeConnQ S k (I.L ω m s y) (covD (yAct S) (I.B s) k (I.L ω m s) y)) t x =
      yInl (A.quadraticConn j t x) := by
    simp_rw [sum_connQ]
    exact duhamel_inl I j t x _
  have fCurrent (j : ℕ) :
      dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) (fun s y => ∑ k,
        derivativeHiggsCurrentQ S k (I.L ω m s y)
          (covD (yAct S) (I.B s) k (I.L ω m s) y)) t x =
      yInl (A.quadraticHiggsCurrent j t x) := by
    simp_rw [sum_currentQ]
    exact duhamel_inl I j t x _
  have fMixed (j : ℕ) :
      dyadicDuhamel (yKernel I.q I.p) χ ((2 : ℝ) ^ j) (fun s y => ∑ k,
        derivativeMixedQ S k (I.L ω m s y) (covD (yAct S) (I.B s) k (I.L ω m s) y)) t x =
      yInr (A.quadraticMixed j t x) := by
    simp_rw [sum_mixedQ]
    exact duhamel_inr I j t x _
  have fstD (l : Fin 2) (j : ℕ) :
      (covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x).fst = c l j := by
    change (D l j).fst = _
    rw [hD]
    exact add_zero _
  have sndD (l : Fin 2) (j : ℕ) :
      (covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x).snd = h l j := by
    change (D l j).snd = _
    rw [hD]
    exact zero_add _
  have bracketD (l : Fin 2) (F : Conn) (j : ℕ) :
      derivativeBracketProjection S l (yInl F ⊗ₜ[ℝ]
        covD (yAct S) (I.B t) l ((I.D ϰ ω m).ansatz.linear j t) x) =
        derivativeBracketProjection S l (yInl F ⊗ₜ[ℝ] yInl (c l j)) := by
    apply PiLp.ext
    intro i
    simp only [bracketProjection_tmul, fstD, inl_conn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [project_derivativeTriple I ϰ ω m t x hθ (derivativeConnQ S) _
      _ _ (hcap _) (hi (derivativeConnQ S) (by simp)) fConn, bracketD]
    apply PiLp.ext
    intro i
    rw [WithLp.ofLp_add, Pi.add_apply,
      bracket_resonance (T := I.T) hθ S (fun j => A.quadraticConn j t x) c hc i]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, hC]
    rfl
  · simp_rw [project_derivativeTriple I ϰ ω m t x hθ (derivativeHiggsCurrentQ S) _
      _ _ (hcap _) (hi (derivativeHiggsCurrentQ S) (by simp)) fCurrent, bracketD]
    apply PiLp.ext
    intro i
    rw [bracket_resonance (T := I.T) hθ S (fun j => A.quadraticHiggsCurrent j t x) c hc i]
    rfl
  · intro l
    rw [project_derivativeTriple I ϰ ω m t x hθ (derivativeMixedQ S) _
      l _ (hcap l) (hi _ (by simp)) fMixed]
    simp_rw [mixedProjection_tmul, inr_higgs, sndD, hC]
    rfl
  · simp_rw [project_derivativeTriple I ϰ ω m t x hθ (derivativeConnQ S) _
      _ _ (hcap _) (hi (derivativeConnQ S) (by simp)) fConn, actionProjection_tmul, inl_conn, sndD]
    rfl
  · simp_rw [project_derivativeTriple I ϰ ω m t x hθ (derivativeHiggsCurrentQ S) _
      _ _ (hcap _) (hi (derivativeHiggsCurrentQ S) (by simp)) fCurrent,
      actionProjection_tmul, inl_conn, sndD, hH]
    rfl
  · have swap (l : Fin 2) :
        (∑' v : R, S.ρStar (c l v.1.1 l) (A.quadraticMixed v.1.2 t x)) =
          ∑' v : R, S.ρStar (c l v.1.2 l) (A.quadraticMixed v.1.1 t x) :=
      (swapResonance I.T (thetaOf ϰ)).tsum_eq
        (fun (v : R) => S.ρStar (c l v.1.2 l) (A.quadraticMixed v.1.1 t x))
    change (∑ l, ∑' v : R, S.ρStar (c l v.1.1 l) (A.quadraticMixed v.1.2 t x)) = _
    simp_rw [swap]
    apply Finset.sum_congr rfl
    intro l _
    have project := project_derivativeTriple I ϰ ω m t x hθ (derivativeMixedQ S) _ l
      ((derivativeActionProjection S l).comp (TensorProduct.comm ℝ Y Y).toLinearMap)
      (hcap l) (hi _ (by simp)) fMixed
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
      actionProjection_tmul, fstD, inr_higgs] using project.symm

end Blocks

end YangMillsGlobal.Proofs.CutoffEnhancement

end
