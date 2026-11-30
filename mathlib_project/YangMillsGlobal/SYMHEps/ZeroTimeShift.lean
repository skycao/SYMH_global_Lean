/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.SYMHEps.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Operations
import YangMillsGlobal.YMFlow.TorusCalculus

/-!
# Derivative-free zeroth-order coefficient of the SYMH-ε difference

The zeroth-order coefficient `symhDiffZerothCoeff` of the coupled regularized SYMH difference
(`Yang-Mills_Global.tex` L1705–1720, `main:eq-SYMH-eps`) contains first derivatives of `A`, `B`
and `Φ`. This file splits it as `R = R̃ + ∑_j ∂_j D_j`, where the shift coefficient `D_j` is
linear in the values of `(A, B, Φ)` and the reduced coefficient `R̃` is a polynomial in the values
of `(A, A', B, Φ, Φ')` and the counterterms. Neither contains a derivative.
-/

public section

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open scoped ContDiff TensorProduct

section SymhZeroTimeShift

/-! ### Local calculus and `WithLp` helpers -/

private theorem torusPartial_clm_comp_shift {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {f : Torus2 → F} (hf : ContDiff ℝ 1 (f ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => L (f y)) x = L (torusPartial j f x) := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  have hd := hf.differentiable (by simp) y
  have h := L.hasFDerivAt.comp y hd.hasFDerivAt
  change HasFDerivAt ((fun z => L (f z)) ∘ torusProj) _ y at h
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusPartial_torusProj hd]
  rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem torusPartial_oneForm_apply_shift {u : Torus2 → OneFormVal 𝔤}
    (hu : ContDiff ℝ 1 (u ∘ torusProj)) (j i : Fin 2) (x : Torus2) :
    (torusPartial j u x) i = torusPartial j (fun y => u y i) x :=
  (torusPartial_clm_comp_shift (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i) hu j x).symm

omit [FiniteDimensional ℝ 𝔤] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
private theorem symhPair_toLp_add (X X' : OneFormVal 𝔤) (Y Y' : V) :
    (WithLp.toLp 2 (X, Y) + WithLp.toLp 2 (X', Y') : WithLp 2 (OneFormVal 𝔤 × V)) =
      WithLp.toLp 2 (X + X', Y + Y') := rfl

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
private theorem symhPair_toLp_smul (c : ℝ) (X : OneFormVal 𝔤) (Y : V) :
    (c • WithLp.toLp 2 (X, Y) : WithLp 2 (OneFormVal 𝔤 × V)) =
      WithLp.toLp 2 (c • X, c • Y) := rfl

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
private theorem symhOneForm_toLp_add (f g : Fin 2 → 𝔤) :
    (WithLp.toLp 2 f + WithLp.toLp 2 g : OneFormVal 𝔤) = WithLp.toLp 2 (f + g) := rfl

omit [FiniteDimensional ℝ 𝔤] in
private theorem symhOneForm_toLp_smul (c : ℝ) (f : Fin 2 → 𝔤) :
    (c • WithLp.toLp 2 f : OneFormVal 𝔤) = WithLp.toLp 2 (c • f) := rfl

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
private theorem symhSingle_one_zero (c : 𝔤) :
    Pi.single (M := fun _ : Fin 2 => 𝔤) (1 : Fin 2) c 0 = 0 := by simp

omit [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤] in
private theorem symhSingle_zero_one (c : 𝔤) :
    Pi.single (M := fun _ : Fin 2 => 𝔤) (0 : Fin 2) c 1 = 0 := by simp

omit [FiniteDimensional ℝ 𝔤] in
private theorem symhSingle_smul (c : ℝ) (j : Fin 2) (X : 𝔤) (k : Fin 2) :
    Pi.single (M := fun _ : Fin 2 => 𝔤) j (c • X) k =
      c • Pi.single (M := fun _ : Fin 2 => 𝔤) j X k := by
  by_cases h : k = j
  · subst h
    simp
  · simp [h]

/-! ### The shift coefficient `D_j` -/

/-- Diagonal part of connection component `k` of `D_j` at values `(A, B)`:
`(a, w) ↦ 2 [a_j, A_k] − [a_k, B_j]`. -/
@[expose] noncomputable def symhDiffShiftDiagComp (S : YMHSetting n 𝔤 V)
    (Ax Bx : OneFormVal 𝔤) (j k : Fin 2) : OneFormVal 𝔤 × V →ₗ[ℝ] 𝔤 where
  toFun p := (2 : ℝ) • S.bracket (p.1 j) (Ax k) - S.bracket (p.1 k) (Bx j)
  map_add' p q := by
    simp only [Prod.fst_add, PiLp.add_apply, map_add, LinearMap.add_apply, smul_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, PiLp.smul_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_sub]
    rw [smul_comm c (2 : ℝ)]

/-- Trace part of `D_j`, placed in component `j`: `(a, w) ↦ −∑_i [a_i, A_i] + 𝐁(w ⊗ Φ)`. -/
@[expose] noncomputable def symhDiffShiftTrace (S : YMHSetting n 𝔤 V) (Ax : OneFormVal 𝔤)
    (Φx : V) : OneFormVal 𝔤 × V →ₗ[ℝ] 𝔤 where
  toFun p := -(∑ i : Fin 2, S.bracket (p.1 i) (Ax i)) + bil S (p.2 ⊗ₜ[ℝ] Φx)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, map_add, LinearMap.add_apply,
      Finset.sum_add_distrib, TensorProduct.add_tmul, neg_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, map_smul, LinearMap.smul_apply,
      ← TensorProduct.smul_tmul', RingHom.id_apply, ← Finset.smul_sum, smul_add, smul_neg]

/-- Higgs component of `D_j` at values `(B, Φ)`: `(a, w) ↦ 2 ρ_*(a_j) Φ + ρ_*(B_j) w`. -/
@[expose] noncomputable def symhDiffShiftHiggsComp (S : YMHSetting n 𝔤 V)
    (Bx : OneFormVal 𝔤) (Φx : V) (j : Fin 2) : OneFormVal 𝔤 × V →ₗ[ℝ] V where
  toFun p := (2 : ℝ) • S.ρStar (p.1 j) Φx + S.ρStar (Bx j) p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, map_add,
      add_apply, smul_add]
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, map_smul,
      smul_apply, RingHom.id_apply, smul_add]
    rw [smul_comm c (2 : ℝ)]

/-- The shift coefficient at field values `(A, B, Φ)`, on the Hilbert product `𝔤² × V`. -/
@[expose] noncomputable def symhDiffShiftVal (S : YMHSetting n 𝔤 V) (Ax Bx : OneFormVal 𝔤)
    (Φx : V) (j : Fin 2) :
    WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
  symhDiffLift (LinearMap.prod
    ((WithLp.linearEquiv 2 ℝ (∀ _ : Fin 2, 𝔤)).symm.toLinearMap ∘ₗ
      (LinearMap.pi (fun k => symhDiffShiftDiagComp S Ax Bx j k) +
        LinearMap.single ℝ (fun _ : Fin 2 => 𝔤) j ∘ₗ symhDiffShiftTrace S Ax Φx))
    (symhDiffShiftHiggsComp S Bx Φx j))

theorem symhDiffShiftVal_apply (S : YMHSetting n 𝔤 V) (Ax Bx : OneFormVal 𝔤) (Φx : V)
    (j : Fin 2) (a : OneFormVal 𝔤) (w : V) :
    symhDiffShiftVal S Ax Bx Φx j (WithLp.toLp 2 (a, w)) =
      WithLp.toLp 2 ((WithLp.toLp 2 (fun k =>
          (2 : ℝ) • S.bracket (a j) (Ax k) - S.bracket (a k) (Bx j) +
            Pi.single (M := fun _ : Fin 2 => 𝔤) j
              (-(∑ i : Fin 2, S.bracket (a i) (Ax i)) + bil S (w ⊗ₜ[ℝ] Φx)) k) :
          OneFormVal 𝔤),
        (2 : ℝ) • S.ρStar (a j) Φx + S.ρStar (Bx j) w) := by
  unfold symhDiffShiftVal symhDiffShiftDiagComp symhDiffShiftTrace symhDiffShiftHiggsComp
  rw [symhDiffLift_apply]
  rfl

/-- Shift coefficient `D_j(x) = D_j(A(x), B(x), Φ(x))` of the coupled SYMH-ε difference:
`D_j(a, w) = (k ↦ 2[a_j, A_k] − [a_k, B_j] + δ_{jk}(−∑_i [a_i, A_i] + 𝐁(w ⊗ Φ)),
2 ρ_*(a_j) Φ + ρ_*(B_j) w)`. It contains no derivative. -/
@[expose] noncomputable def symhDiffShiftCoeff (S : YMHSetting n 𝔤 V)
    (A B : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) (j : Fin 2) (x : Torus2) :
    WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
  symhDiffShiftVal S (A x) (B x) (Φ x) j

private theorem symhDiffShiftVal_add (S : YMHSetting n 𝔤 V) (Ax Bx Ax' Bx' : OneFormVal 𝔤)
    (Φx Φx' : V) (j : Fin 2) :
    symhDiffShiftVal S (Ax + Ax') (Bx + Bx') (Φx + Φx') j =
      symhDiffShiftVal S Ax Bx Φx j + symhDiffShiftVal S Ax' Bx' Φx' j := by
  refine ContinuousLinearMap.ext fun e => ?_
  obtain ⟨⟨a, w⟩, rfl⟩ : ∃ p, e = WithLp.toLp 2 p := ⟨WithLp.ofLp e, rfl⟩
  rw [add_apply, symhDiffShiftVal_apply, symhDiffShiftVal_apply,
    symhDiffShiftVal_apply, symhPair_toLp_add, symhOneForm_toLp_add]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> dsimp only
  · refine congrArg (WithLp.toLp 2) (funext fun k => ?_)
    simp only [WithLp.equiv, Pi.add_apply, PiLp.add_apply, map_add,
      TensorProduct.tmul_add, Finset.sum_add_distrib, neg_add, smul_add, Pi.single_add]
    abel
  · simp only [PiLp.add_apply, map_add, add_apply, smul_add]
    abel

private theorem symhDiffShiftVal_smul (S : YMHSetting n 𝔤 V) (c : ℝ) (Ax Bx : OneFormVal 𝔤)
    (Φx : V) (j : Fin 2) :
    symhDiffShiftVal S (c • Ax) (c • Bx) (c • Φx) j = c • symhDiffShiftVal S Ax Bx Φx j := by
  refine ContinuousLinearMap.ext fun e => ?_
  obtain ⟨⟨a, w⟩, rfl⟩ : ∃ p, e = WithLp.toLp 2 p := ⟨WithLp.ofLp e, rfl⟩
  rw [smul_apply, symhDiffShiftVal_apply, symhDiffShiftVal_apply,
    symhPair_toLp_smul, symhOneForm_toLp_smul]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> dsimp only
  · refine congrArg (WithLp.toLp 2) (funext fun k => ?_)
    simp only [WithLp.equiv, Pi.smul_apply, PiLp.smul_apply, map_smul,
      TensorProduct.tmul_smul, ← Finset.smul_sum, ← smul_neg, ← smul_add, symhSingle_smul]
    rw [smul_add, smul_sub, smul_comm (2 : ℝ) c]
  · simp only [PiLp.smul_apply, map_smul, smul_apply, smul_add]
    rw [smul_comm c (2 : ℝ)]

/-- `D_j` as a continuous linear function of the field values `(A, B, Φ)`. -/
private noncomputable def symhDiffShiftLin (S : YMHSetting n 𝔤 V) (j : Fin 2) :
    (OneFormVal 𝔤 × OneFormVal 𝔤 × V) →L[ℝ]
      (WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun f => symhDiffShiftVal S f.1 f.2.1 f.2.2 j
      map_add' := fun f g => symhDiffShiftVal_add S f.1 f.2.1 g.1 g.2.1 f.2.2 g.2.2 j
      map_smul' := fun c f => symhDiffShiftVal_smul S c f.1 f.2.1 f.2.2 j }

/-- The shift coefficient inherits the joint regularity of the three fields. -/
theorem contDiffOn_symhDiffShiftCoeff_lift (S : YMHSetting n 𝔤 V)
    {J : Set (ℝ × (Fin 2 → ℝ))} {m : ℕ∞ω}
    {A B : ℝ → Torus2 → OneFormVal 𝔤} {Φ : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2)) J)
    (hB : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) J)
    (hΦ : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => Φ q.1 (torusProj q.2)) J)
    (j : Fin 2) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      symhDiffShiftCoeff S (A q.1) (B q.1) (Φ q.1) j (torusProj q.2)) J := by
  let fields : ℝ × (Fin 2 → ℝ) → OneFormVal 𝔤 × OneFormVal 𝔤 × V :=
    fun q => (A q.1 (torusProj q.2), B q.1 (torusProj q.2), Φ q.1 (torusProj q.2))
  have hFields : ContDiffOn ℝ m fields J := hA.prodMk (hB.prodMk hΦ)
  have hEq : (fun q : ℝ × (Fin 2 → ℝ) =>
      symhDiffShiftCoeff S (A q.1) (B q.1) (Φ q.1) j (torusProj q.2)) =
        (symhDiffShiftLin S j) ∘ fields := by
    funext q
    rfl
  rw [hEq]
  exact (symhDiffShiftLin S j).contDiff.comp_contDiffOn hFields

/-- `∂_j D_j` is the shift coefficient evaluated at `(∂_j A, ∂_j B, ∂_j Φ)`. -/
theorem torusPartial_symhDiffShiftCoeff (S : YMHSetting n 𝔤 V)
    {A B : Torus2 → OneFormVal 𝔤} {Φ : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hΦ : ContDiff ℝ 1 (Φ ∘ torusProj)) (j : Fin 2) (x : Torus2) :
    torusPartial j (symhDiffShiftCoeff S A B Φ j) x =
      symhDiffShiftVal S (torusPartial j A x) (torusPartial j B x) (torusPartial j Φ x) j := by
  have hF : ContDiff ℝ 1 ((fun y => (A y, B y, Φ y)) ∘ torusProj) := hA.prodMk (hB.prodMk hΦ)
  have h₁ : torusPartial j (fun y => (A y, B y, Φ y)) x =
      (torusPartial j A x, torusPartial j B x, torusPartial j Φ x) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (torusPartial_clm_comp_shift (ContinuousLinearMap.fst ℝ _ _) hF j x).symm
    · exact (torusPartial_clm_comp_shift
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) hF j x).symm
    · exact (torusPartial_clm_comp_shift
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) hF j x).symm
  have hD : symhDiffShiftCoeff S A B Φ j = fun y => symhDiffShiftLin S j (A y, B y, Φ y) := rfl
  have hComp := torusPartial_clm_comp_shift (f := fun y => (A y, B y, Φ y))
    (G := WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V))
    (symhDiffShiftLin S j) hF j x
  rw [h₁] at hComp
  rw [hD]
  exact hComp

/-! ### The reduced zeroth-order coefficient `R̃` -/

/-- Connection component `k` of `R̃`: `(a, w) ↦ ∑_j ([a_j, [A_j, A_k]] + [A'_j, [a_j, A_k]]
+ [A'_j, [A'_j, a_k]]) − ([a_k, ∑_j [A_j, B_j]] + [A'_k, ∑_j [a_j, B_j]])
+ (𝐁(Φ' ⊗ ρ_*(a_k) Φ) + (𝐁(w ⊗ ρ_*(A_k) Φ) + 𝐁(Φ' ⊗ ρ_*(A'_k) w))) + C^A(a_k)`. -/
@[expose] noncomputable def symhConnDiffReducedComp (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    (A A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (k : Fin 2) (x : Torus2) :
    OneFormVal 𝔤 × V →ₗ[ℝ] 𝔤 where
  toFun p := ∑ j : Fin 2,
        (S.bracket (p.1 j) (S.bracket (A x j) (A x k))
          + S.bracket (A' x j) (S.bracket (p.1 j) (A x k))
          + S.bracket (A' x j) (S.bracket (A' x j) (p.1 k)))
      - (S.bracket (p.1 k) (∑ j : Fin 2, S.bracket (A x j) (B x j))
        + S.bracket (A' x k) (∑ j : Fin 2, S.bracket (p.1 j) (B x j)))
      + (symhCurrentDiffConnCoeff S Φ Φ' k x p.1
        + (bil S (p.2 ⊗ₜ[ℝ] S.ρStar (A x k) (Φ x))
          + bil S (Φ' x ⊗ₜ[ℝ] S.ρStar (A' x k) p.2)))
      + CA (p.1 k)
  map_add' p q := by
    simp only [Fin.sum_univ_two, Prod.fst_add, Prod.snd_add, PiLp.add_apply, map_add,
      LinearMap.add_apply, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    abel
  map_smul' c p := by
    simp only [Fin.sum_univ_two, Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, map_smul,
      map_add, LinearMap.smul_apply,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', RingHom.id_apply, smul_add,
      smul_sub]

/-- Dependence of the reduced Higgs coefficient on `a`:
`a ↦ ∑_j (ρ_*(a_j) ρ_*(A_j) Φ + ρ_*(A'_j) ρ_*(a_j) Φ + ρ_*([a_j, B_j]) Φ)`. -/
@[expose] noncomputable def symhHiggsDiffReducedConnCoeff (S : YMHSetting n 𝔤 V)
    (A A' B : Torus2 → OneFormVal 𝔤) (Φ : Torus2 → V) (x : Torus2) :
    OneFormVal 𝔤 →ₗ[ℝ] V where
  toFun a := ∑ j : Fin 2,
    (S.ρStar (a j) (S.ρStar (A x j) (Φ x)) + S.ρStar (A' x j) (S.ρStar (a j) (Φ x))
      + S.ρStar (S.bracket (a j) (B x j)) (Φ x))
  map_add' a b := by
    simp only [PiLp.add_apply, map_add, LinearMap.add_apply, add_apply,
      Finset.sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [PiLp.smul_apply, map_smul, LinearMap.smul_apply,
      smul_apply, RingHom.id_apply, Finset.smul_sum, smul_add]

/-- Dependence of the reduced Higgs coefficient on `w`:
`∑_j ρ_*(A'_j)² + ρ_*(∑_j [A'_j, B_j]) − cubicDiffCLM Φ Φ' + C^Φ`. -/
@[expose] noncomputable def symhHiggsDiffReducedHiggsCoeff (S : YMHSetting n 𝔤 V)
    (CΦ : V →ₗ[ℝ] V) (A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (x : Torus2) :
    V →L[ℝ] V :=
  (∑ j : Fin 2, (S.ρStar (A' x j)).comp (S.ρStar (A' x j)))
    + S.ρStar (∑ j : Fin 2, S.bracket (A' x j) (B x j))
    - cubicDiffCLM (Φ x) (Φ' x) + LinearMap.toContinuousLinearMap CΦ

/-- Reduced zeroth-order coefficient `R̃(x)`: a polynomial in the values of
`(A, A', B, Φ, Φ')` and the counterterms, with no derivative. -/
@[expose] noncomputable def symhDiffReducedZerothCoeff (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V) (A A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V)
    (x : Torus2) :
    WithLp 2 (OneFormVal 𝔤 × V) →L[ℝ] WithLp 2 (OneFormVal 𝔤 × V) :=
  symhDiffLift (LinearMap.prod
    ((WithLp.linearEquiv 2 ℝ (∀ _ : Fin 2, 𝔤)).symm.toLinearMap ∘ₗ
      LinearMap.pi (fun k => symhConnDiffReducedComp S CA A A' B Φ Φ' k x))
    ((symhHiggsDiffReducedConnCoeff S A A' B Φ x).coprod
      (symhHiggsDiffReducedHiggsCoeff S CΦ A' B Φ Φ' x).toLinearMap))

theorem symhDiffReducedZerothCoeff_apply (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    (CΦ : V →ₗ[ℝ] V) (A A' B : Torus2 → OneFormVal 𝔤) (Φ Φ' : Torus2 → V) (x : Torus2)
    (a : OneFormVal 𝔤) (w : V) :
    symhDiffReducedZerothCoeff S CA CΦ A A' B Φ Φ' x (WithLp.toLp 2 (a, w)) =
      WithLp.toLp 2 ((WithLp.toLp 2
          (fun k => symhConnDiffReducedComp S CA A A' B Φ Φ' k x (a, w)) : OneFormVal 𝔤),
        symhHiggsDiffReducedConnCoeff S A A' B Φ x a
          + symhHiggsDiffReducedHiggsCoeff S CΦ A' B Φ Φ' x w) := by
  unfold symhDiffReducedZerothCoeff
  rw [symhDiffLift_apply]
  rfl

/-! ### The splitting `R = R̃ + ∑_j ∂_j D_j` -/

/-- The zeroth-order coefficient of the coupled SYMH-ε difference splits as the
derivative-free reduced coefficient plus the divergence of the derivative-free shift
coefficients. Only `A`, `B`, `Φ` are differentiated, so only they need to be `C¹`. -/
theorem symhDiffZerothCoeff_eq_reduced_add_torusPartial_shift (S : YMHSetting n 𝔤 V)
    (CA : 𝔤 →ₗ[ℝ] 𝔤) (CΦ : V →ₗ[ℝ] V) {A A' B : Torus2 → OneFormVal 𝔤} {Φ Φ' : Torus2 → V}
    (hA : ContDiff ℝ 1 (A ∘ torusProj)) (hB : ContDiff ℝ 1 (B ∘ torusProj))
    (hΦ : ContDiff ℝ 1 (Φ ∘ torusProj)) (x : Torus2) :
    symhDiffZerothCoeff S CA CΦ A A' B Φ Φ' x =
      symhDiffReducedZerothCoeff S CA CΦ A A' B Φ Φ' x +
        ∑ j : Fin 2, torusPartial j (symhDiffShiftCoeff S A B Φ j) x := by
  have hAc (j i : Fin 2) := torusPartial_oneForm_apply_shift hA j i x
  have hBc (j i : Fin 2) := torusPartial_oneForm_apply_shift hB j i x
  simp only [torusPartial_symhDiffShiftCoeff S hA hB hΦ, Fin.sum_univ_two]
  refine ContinuousLinearMap.ext fun e => ?_
  obtain ⟨⟨a, w⟩, rfl⟩ : ∃ p, e = WithLp.toLp 2 p := ⟨WithLp.ofLp e, rfl⟩
  simp only [add_apply, symhDiffZerothCoeff_apply,
    symhDiffReducedZerothCoeff_apply, symhDiffShiftVal_apply]
  rw [symhPair_toLp_add, symhPair_toLp_add, symhOneForm_toLp_add, symhOneForm_toLp_add]
  refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_) <;> dsimp only
  · -- connection components
    refine congrArg (WithLp.toLp 2) (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)) <;>
      simp only [Pi.add_apply, symhConnDiffZerothComp, symhConnDiffReducedComp,
        deturckDiffZerothComp, symhCurrentDiffZeroth_apply, symhCurrentDiffHiggsCoeff,
        LinearMap.coe_mk, AddHom.coe_mk, divFlat, hAc, hBc, Fin.sum_univ_two,
        Pi.single_eq_same, symhSingle_one_zero, symhSingle_zero_one, map_add,
        TensorProduct.tmul_add, add_zero] <;>
      abel
  · -- Higgs component
    simp only [symhHiggsDiffZeroth_apply, symhHiggsDiffConnCoeff, symhHiggsDiffHiggsCoeff,
      symhHiggsDiffReducedConnCoeff, symhHiggsDiffReducedHiggsCoeff, LinearMap.coe_mk,
      AddHom.coe_mk, add_apply, sub_apply,
      ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap', divFlat, hBc,
      Fin.sum_univ_two, map_add]
    abel

end SymhZeroTimeShift

end YangMillsGlobal
