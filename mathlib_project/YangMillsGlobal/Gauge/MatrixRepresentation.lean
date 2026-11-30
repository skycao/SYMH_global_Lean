/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Frozen.Gauge.IsHolderGauge
public import YangMillsGlobal.Frozen.Gauge.MatrixOf
public import YangMillsGlobal.Frozen.Setting.YMHSetting
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Topology.ContinuousMap.Compact

/-! # Lipschitz bound for the matrix-group representation -/

public section

open Filter
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise

namespace YangMillsGlobal

/-- A bound at the first `N` powers yields an inverse-`N` bound at the first power. -/
private theorem norm_sub_one_le_of_pow {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    (U : R) {N : ℕ} (hN : 0 < N)
    {M : ℝ} (hpow : ∀ j < N, ‖U ^ j - 1‖ ≤ 1 / 2) (hM : ‖U ^ N - 1‖ ≤ M) :
    ‖U - 1‖ ≤ 2 * M / N := by
  set A : R := ∑ j ∈ Finset.range N, U ^ j with hA
  have hgeom : A * (U - 1) = U ^ N - 1 := geom_sum_mul U N
  have hAN : ‖A - (N : R)‖ ≤ N / 2 := by
    have : A - (N : R) = ∑ j ∈ Finset.range N, (U ^ j - 1) := by
      simp [hA, Finset.sum_sub_distrib]
    rw [this]
    calc ‖∑ j ∈ Finset.range N, (U ^ j - 1)‖ ≤ ∑ j ∈ Finset.range N, ‖U ^ j - 1‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N, (1 / 2 : ℝ) :=
          Finset.sum_le_sum fun j hj => hpow j (Finset.mem_range.1 hj)
      _ = N / 2 := by simp; ring
  have hkey : (N : R) * (U - 1) = (U ^ N - 1) - (A - (N : R)) * (U - 1) := by
    rw [← hgeom]; noncomm_ring
  have hNorm : (N : ℝ) * ‖U - 1‖ ≤ M + N / 2 * ‖U - 1‖ := by
    have h1 : ‖(N : R) * (U - 1)‖ = (N : ℝ) * ‖U - 1‖ := by
      rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
    rw [← h1, hkey]
    calc ‖(U ^ N - 1) - (A - (N : R)) * (U - 1)‖
        ≤ ‖U ^ N - 1‖ + ‖(A - (N : R)) * (U - 1)‖ := norm_sub_le _ _
      _ ≤ M + ‖A - (N : R)‖ * ‖U - 1‖ := add_le_add hM (norm_mul_le _ _)
      _ ≤ M + N / 2 * ‖U - 1‖ := by gcongr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hNpos]
  nlinarith [norm_nonneg (U - 1)]

/-- Floor workaround: for `1 ≤ x` there is `N ≥ 1` with `N ≤ x ≤ 2N`. -/
theorem exists_nat_le_le_two_mul {x : ℝ} (hx : 1 ≤ x) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ x ∧ x ≤ 2 * N := by
  have h1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
  refine ⟨⌊x⌋₊, h1, Nat.floor_le (by linarith), ?_⟩
  have h2 := Nat.lt_floor_add_one x
  have h3 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  linarith

/-- Elementwise norm: left multiplication by an orthogonal matrix costs a factor `n`. -/
theorem norm_unitary_mul_le {n : ℕ} {A X : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.unitaryGroup (Fin n) ℝ) : ‖A * X‖ ≤ n * ‖X‖ := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j => ?_
  rw [Matrix.mul_apply]
  calc ‖∑ k, A i k * X k j‖ ≤ ∑ k, ‖A i k * X k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, ‖X‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]
        calc ‖A i k‖ * ‖X k j‖ ≤ 1 * ‖X‖ :=
              mul_le_mul (entry_norm_bound_of_unitary hA i k)
                (Matrix.norm_apply_le_norm X) (norm_nonneg _) zero_le_one
          _ = ‖X‖ := one_mul _
    _ = n * ‖X‖ := by simp

namespace YMHSetting

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (S : YMHSetting n 𝔤 V)

/-- `ρ` as a continuous linear operator. -/
@[expose] def representationOperator (k : S.G) : V →L[ℝ] V := ((S.ρ k : V ≃ₗᵢ[ℝ] V) : V →L[ℝ] V)

theorem matrixOf_mul (k l : S.G) : S.matrixOf (k * l) = S.matrixOf k * S.matrixOf l := rfl
theorem matrixOf_one : S.matrixOf 1 = 1 := rfl
theorem matrixOf_mem_unitary (k : S.G) : S.matrixOf k ∈ Matrix.unitaryGroup (Fin n) ℝ :=
  (k : Matrix.orthogonalGroup (Fin n) ℝ).2
theorem matrixOf_injective : Function.Injective S.matrixOf :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
theorem isInducing_matrixOf : Topology.IsInducing S.matrixOf :=
  Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal

theorem representationOperator_apply (k : S.G) (v : V) :
    S.representationOperator k v = S.ρ k v := rfl
theorem representationOperator_one : S.representationOperator 1 = 1 := by
  ext v
  simp [representationOperator_apply]
theorem representationOperator_mul (k l : S.G) :
    S.representationOperator (k * l) = S.representationOperator k * S.representationOperator l := by
  ext v; simp [representationOperator_apply]
theorem representationOperator_pow (k : S.G) (j : ℕ) :
    S.representationOperator (k ^ j) = S.representationOperator k ^ j := by
  induction j with
  | zero => simp [representationOperator_one]
  | succ j ih => rw [pow_succ, representationOperator_mul, ih, pow_succ]
theorem norm_representationOperator_le (k : S.G) : ‖S.representationOperator k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [representationOperator_apply]
theorem norm_representationOperator_sub_one_le_two (k : S.G) :
    ‖S.representationOperator k - 1‖ ≤ 2 := by
  have h1 : ‖(1 : V →L[ℝ] V)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
  linarith [norm_sub_le (S.representationOperator k) 1, S.norm_representationOperator_le k]

theorem norm_matrixOf_pow_sub_one_le (k : S.G) (j : ℕ) :
    ‖S.matrixOf (k ^ j) - 1‖ ≤ j * (n * ‖S.matrixOf k - 1‖) := by
  induction j with
  | zero => simp [matrixOf_one]
  | succ j ih =>
    have h : S.matrixOf (k ^ (j + 1)) - 1 =
        S.matrixOf (k ^ j) * (S.matrixOf k - 1) + (S.matrixOf (k ^ j) - 1) := by
      rw [pow_succ, matrixOf_mul, mul_sub, mul_one]; abel
    rw [h]
    calc _ ≤ ‖S.matrixOf (k ^ j) * (S.matrixOf k - 1)‖ + ‖S.matrixOf (k ^ j) - 1‖ := norm_add_le _ _
      _ ≤ n * ‖S.matrixOf k - 1‖ + j * (n * ‖S.matrixOf k - 1‖) :=
          add_le_add (norm_unitary_mul_le (S.matrixOf_mem_unitary _)) ih
      _ = ((j + 1 : ℕ) : ℝ) * (n * ‖S.matrixOf k - 1‖) := by push_cast; ring

/-- Continuity radius of `ρ` at the identity, in the ambient elementwise norm. -/
theorem exists_radius_representationOperator :
    ∃ δ > 0, ∀ k : S.G, ‖S.matrixOf k - 1‖ < δ → ‖S.representationOperator k - 1‖ ≤ 1 / 2 := by
  have hc : Filter.Tendsto S.representationOperator (𝓝 1) (𝓝 (S.representationOperator 1)) :=
    S.continuous_ρ.tendsto 1
  rw [representationOperator_one] at hc
  have hev : ∀ᶠ k in 𝓝 (1 : S.G), ‖S.representationOperator k - 1‖ < 1 / 2 := by
    have := hc.eventually (Metric.ball_mem_nhds (1 : V →L[ℝ] V) (by norm_num : (0:ℝ) < 1 / 2))
    simpa [Metric.mem_ball, dist_eq_norm] using this
  rw [S.isInducing_matrixOf.nhds_eq_comap, matrixOf_one, Filter.eventually_comap] at hev
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  exact ⟨δ, hδ, fun k hk =>
    (hball (y := S.matrixOf k) (by rwa [dist_eq_norm]) k rfl).le⟩

/-- Lipschitz bound at the identity. -/
theorem exists_norm_representationOperator_sub_one_le :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k : S.G, ‖S.representationOperator k - 1‖ ≤ L * ‖S.matrixOf k - 1‖ := by
  obtain ⟨δ, hδ, hrad⟩ := S.exists_radius_representationOperator
  have hn : (0 : ℝ) < n + 1 := by positivity
  refine ⟨8 * (n + 1) / δ, div_nonneg (by positivity) hδ.le, fun k => ?_⟩
  rcases eq_or_lt_of_le (norm_nonneg (S.matrixOf k - 1)) with h0 | hpos
  · have hk : k = 1 := S.matrixOf_injective (by
      rw [matrixOf_one]; exact sub_eq_zero.1 (norm_eq_zero.1 h0.symm))
    rw [hk, representationOperator_one, sub_self, norm_zero]
    exact mul_nonneg (div_nonneg (by positivity) hδ.le) (norm_nonneg _)
  · have hpos' : 0 < (n + 1 : ℝ) * ‖S.matrixOf k - 1‖ := mul_pos hn hpos
    by_cases hsmall : (n + 1 : ℝ) * ‖S.matrixOf k - 1‖ ≤ δ
    · have hx : 1 ≤ δ / ((n + 1) * ‖S.matrixOf k - 1‖) := (one_le_div hpos').2 hsmall
      obtain ⟨N, hN, hNx, hxN⟩ := exists_nat_le_le_two_mul hx
      have hpow : ∀ j < N, ‖S.representationOperator k ^ j - 1‖ ≤ 1 / 2 := fun j hj => by
        rw [← representationOperator_pow]
        refine hrad _ ((S.norm_matrixOf_pow_sub_one_le k j).trans_lt ?_)
        have hj' : (j : ℝ) < δ / ((n + 1) * ‖S.matrixOf k - 1‖) :=
          lt_of_lt_of_le (by exact_mod_cast hj) hNx
        calc (j : ℝ) * (n * ‖S.matrixOf k - 1‖) ≤ j * ((n + 1) * ‖S.matrixOf k - 1‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (by linarith) hpos.le) (Nat.cast_nonneg j)
          _ < δ / ((n + 1) * ‖S.matrixOf k - 1‖) * ((n + 1) * ‖S.matrixOf k - 1‖) :=
              mul_lt_mul_of_pos_right hj' hpos'
          _ = δ := div_mul_cancel₀ _ hpos'.ne'
      have hM : ‖S.representationOperator k ^ N - 1‖ ≤ 2 := by
        rw [← representationOperator_pow]; exact S.norm_representationOperator_sub_one_le_two _
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hδN : δ ≤ 2 * N * ((n + 1) * ‖S.matrixOf k - 1‖) := by
        have := hxN; rw [div_le_iff₀ hpos'] at this; linarith
      calc ‖S.representationOperator k - 1‖ ≤ 2 * 2 / N := norm_sub_one_le_of_pow _ hN hpow hM
        _ ≤ 8 * (n + 1) / δ * ‖S.matrixOf k - 1‖ := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hNpos hδ]; nlinarith
    · have hl : δ < (n + 1 : ℝ) * ‖S.matrixOf k - 1‖ := lt_of_not_ge hsmall
      refine (S.norm_representationOperator_sub_one_le_two k).trans ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith

/-- `g ↦ ρ g` is Lipschitz for the ambient elementwise matrix norm. -/
theorem exists_lipschitz_representationOperator :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g h : S.G,
      ‖S.representationOperator g - S.representationOperator h‖ ≤
        C * ‖S.matrixOf g - S.matrixOf h‖ := by
  obtain ⟨L, hL, hloc⟩ := S.exists_norm_representationOperator_sub_one_le
  refine ⟨L * n, mul_nonneg hL (Nat.cast_nonneg n), fun g h => ?_⟩
  have e1 : S.representationOperator g - S.representationOperator h =
      S.representationOperator h * (S.representationOperator (h⁻¹ * g) - 1) := by
    rw [representationOperator_mul, mul_sub, ← mul_assoc, ← representationOperator_mul,
      mul_inv_cancel, representationOperator_one, one_mul, mul_one]
  have e2 : S.matrixOf (h⁻¹ * g) - 1 = S.matrixOf h⁻¹ * (S.matrixOf g - S.matrixOf h) := by
    rw [mul_sub, ← matrixOf_mul, ← matrixOf_mul, inv_mul_cancel, matrixOf_one]
  calc ‖S.representationOperator g - S.representationOperator h‖
      ≤ ‖S.representationOperator h‖ * ‖S.representationOperator (h⁻¹ * g) - 1‖ := by
        rw [e1]
        exact norm_mul_le _ _
    _ ≤ 1 * (L * ‖S.matrixOf (h⁻¹ * g) - 1‖) :=
        mul_le_mul (S.norm_representationOperator_le h) (hloc _) (norm_nonneg _) zero_le_one
    _ ≤ L * (n * ‖S.matrixOf g - S.matrixOf h‖) := by
        rw [one_mul, e2]
        exact mul_le_mul_of_nonneg_left (norm_unitary_mul_le (S.matrixOf_mem_unitary _)) hL
    _ = L * n * ‖S.matrixOf g - S.matrixOf h‖ := by ring

private theorem holderWith_representationOperator_of_bound {L C β : ℝ≥0}
    (hOp : ∀ g h : S.G, ‖S.representationOperator g - S.representationOperator h‖ ≤
      (L : ℝ) * ‖S.matrixOf g - S.matrixOf h‖)
    {g : Torus2 → S.G} (hMatrix : HolderWith C β (gaugeMatrix S g)) :
    HolderWith (L * C) β (fun x => S.representationOperator (g x)) := by
  intro x y
  have h := ENNReal.ofReal_le_ofReal (hOp (g x) (g y))
  have hdist :
      edist (S.representationOperator (g x)) (S.representationOperator (g y)) ≤
        (L : ℝ≥0∞) * edist (gaugeMatrix S g x) (gaugeMatrix S g y) := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
    change ENNReal.ofReal ‖S.representationOperator (g x) - S.representationOperator (g y)‖ ≤
      (L : ℝ≥0∞) * ENNReal.ofReal ‖S.matrixOf (g x) - S.matrixOf (g y)‖
    simpa only [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_coe_nnreal] using h
  rw [ENNReal.coe_mul, mul_assoc]
  exact hdist.trans (mul_le_mul' le_rfl (hMatrix x y))

/-- The ambient matrix topology induces the topology of the representation field. -/
theorem continuous_representationOperator_comp {g : Torus2 → S.G}
    (hg : Continuous (gaugeMatrix S g)) :
    Continuous (fun x => S.representationOperator (g x)) :=
  S.continuous_ρ.comp (S.isInducing_matrixOf.continuous_iff.mpr hg)

/-- The representation of a Hölder gauge is Hölder in the operator norm. -/
theorem exists_holderWith_representationOperator
    {α : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S α g) :
    ∃ L : ℝ≥0, HolderWith L α.toNNReal (fun x => S.representationOperator (g x)) := by
  have hα : 0 < α := by linarith [hg.1]
  have hfin := hg.2.2.1.ne
  rw [holderNormLtOne, ite_eq_left ⟨hα, hg.2.1⟩] at hfin
  have hMatrix :=
    (eHolderNorm_ne_top.mp (ENNReal.add_ne_top.mp hfin).2).holderWith
  obtain ⟨L, hL, hOp⟩ := S.exists_lipschitz_representationOperator
  exact ⟨_, S.holderWith_representationOperator_of_bound (L := NNReal.mk L hL) hOp hMatrix⟩

/-- Convergence in the frozen gauge norm gives a uniform Hölder bound for the
operator fields of all sufficiently late approximants. -/
theorem exists_eventually_holderWith_representationOperator_of_tendsto
    {ι : Type*} {l : Filter ι} {α : ℝ} {g : Torus2 → S.G}
    (hg : IsHolderGauge S α g) (gSeq : ι → Torus2 → S.G)
    (hlim : Tendsto (fun n => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (gSeq n)))
      l (𝓝 0)) :
    ∃ L : ℝ≥0, HolderWith L α.toNNReal (fun x => S.representationOperator (g x)) ∧
      ∀ᶠ n in l, HolderWith L α.toNNReal (fun x => S.representationOperator (gSeq n x)) := by
  have hα : 0 < α := by linarith [hg.1]
  have hfin := hg.2.2.1.ne
  rw [holderNormLtOne, ite_eq_left ⟨hα, hg.2.1⟩] at hfin
  have hMatrix := eHolderNorm_ne_top.mp (ENNReal.add_ne_top.mp hfin).2
  let C := nnHolderNorm α.toNNReal (gaugeMatrix S g)
  obtain ⟨L, hL, hOp⟩ := S.exists_lipschitz_representationOperator
  let L₀ : ℝ≥0 := NNReal.mk L hL
  refine ⟨L₀ * (C + 1), S.holderWith_representationOperator_of_bound (L := L₀) hOp
    (hMatrix.holderWith.mono (le_add_of_nonneg_right zero_le_one)), ?_⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim 1 one_pos] with n hn
  rw [holderNormLtOne, ite_eq_left ⟨hα, hg.2.1⟩] at hn
  let D := gaugeMatrix S g - gaugeMatrix S (gSeq n)
  have hD : eHolderNorm α.toNNReal D ≤ 1 :=
    (le_add_of_nonneg_left zero_le).trans hn
  have hDH : MemHolder α.toNNReal D :=
    eHolderNorm_ne_top.mp (ne_top_of_le_ne_top ENNReal.one_ne_top hD)
  have hD₁ : HolderWith 1 α.toNNReal D := hDH.holderWith.mono (by
    rw [← ENNReal.coe_le_coe, hDH.coe_nnHolderNorm_eq_eHolderNorm, ENNReal.coe_one]
    exact hD)
  have hDneg : HolderWith 1 α.toNNReal (-D) := by
    simpa using hD₁.smul (-1 : ℝ)
  have heq : gaugeMatrix S (gSeq n) = gaugeMatrix S g + -D := by
    dsimp only [D]
    abel
  apply S.holderWith_representationOperator_of_bound (L := L₀) hOp
  rw [heq]
  exact hMatrix.holderWith.add hDneg

/-- A sequence converging in the gauge norm gives an eventual uniform Hölder
bound for its operator fields. -/
theorem exists_eventually_holderWith_representationOperator
    {α : ℝ} {g : Torus2 → S.G} (hg : IsHolderGauge S α g) (gSeq : ℕ → Torus2 → S.G)
    (hlim : Tendsto (fun n => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (gSeq n)))
      atTop (𝓝 0)) :
    ∃ L : ℝ≥0, HolderWith L α.toNNReal (fun x => S.representationOperator (g x)) ∧
      ∀ᶠ n in atTop, HolderWith L α.toNNReal (fun x => S.representationOperator (gSeq n x)) :=
  S.exists_eventually_holderWith_representationOperator_of_tendsto hg gSeq hlim

/-- The bundled operator fields converge in the supremum norm whenever the
gauge matrices converge in the frozen Hölder norm. -/
theorem tendsto_representationOperatorField_of_holderNormLtOne_filter
    {ι : Type*} {l : Filter ι} {α : ℝ} {g : Torus2 → S.G} (hα : 0 < α) (hα₁ : α < 1)
    (gSeq : ι → Torus2 → S.G)
    (hgc : Continuous (fun x => S.representationOperator (g x)))
    (hgcSeq : ∀ n, Continuous (fun x => S.representationOperator (gSeq n x)))
    (hlim : Tendsto (fun n => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (gSeq n)))
      l (𝓝 0)) :
    Tendsto (fun n => (⟨_, hgcSeq n⟩ : C(Torus2, V →L[ℝ] V))) l
      (𝓝 (⟨_, hgc⟩ : C(Torus2, V →L[ℝ] V))) := by
  obtain ⟨L, hL, hOp⟩ := S.exists_lipschitz_representationOperator
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (L + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hδL : L * δ < ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < L + 1)]
    linarith
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hlim _ (ENNReal.ofReal_pos.mpr hδ)] with n hn
  rw [holderNormLtOne, ite_eq_left ⟨hα, hα₁⟩] at hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (mul_nonneg hL hδ.le)).mpr ?_) hδL
  intro x
  have hx : ‖gaugeMatrix S g x - gaugeMatrix S (gSeq n) x‖ₑ ≤ ENNReal.ofReal δ := by
    exact (le_iSup (fun x : Torus2 => ‖gaugeMatrix S g x - gaugeMatrix S (gSeq n) x‖ₑ) x)
      |>.trans (le_add_of_nonneg_right zero_le) |>.trans hn
  have hx' : ENNReal.ofReal ‖gaugeMatrix S g x - gaugeMatrix S (gSeq n) x‖ ≤
      ENNReal.ofReal δ := by rwa [ofReal_norm]
  have hxR := (ENNReal.ofReal_le_iff_le_toReal ENNReal.ofReal_ne_top).mp hx'
  rw [ENNReal.toReal_ofReal hδ.le] at hxR
  exact (hOp (gSeq n x) (g x)).trans <| mul_le_mul_of_nonneg_left
    (by simpa only [norm_sub_rev, gaugeMatrix, matrixOf] using hxR) hL

/-- Sequential form of convergence of the gauge representation in the
supremum norm. -/
theorem tendsto_representationOperatorField_of_holderNormLtOne
    {α : ℝ} {g : Torus2 → S.G} (hα : 0 < α) (hα₁ : α < 1)
    (gSeq : ℕ → Torus2 → S.G)
    (hgc : Continuous (fun x => S.representationOperator (g x)))
    (hgcSeq : ∀ n, Continuous (fun x => S.representationOperator (gSeq n x)))
    (hlim : Tendsto (fun n => holderNormLtOne α (gaugeMatrix S g - gaugeMatrix S (gSeq n)))
      atTop (𝓝 0)) :
    Tendsto (fun n => (⟨_, hgcSeq n⟩ : C(Torus2, V →L[ℝ] V))) atTop
      (𝓝 (⟨_, hgc⟩ : C(Torus2, V →L[ℝ] V))) :=
  S.tendsto_representationOperatorField_of_holderNormLtOne_filter hα hα₁ gSeq hgc hgcSeq hlim

end YMHSetting
end YangMillsGlobal

end
