/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.RoughDataWeightOf
public import YangMillsGlobal.Frozen.Analysis.TestDual
public import YangMillsGlobal.Frozen.Initial.IsYMFlowFrom
public import YangMillsGlobal.Frozen.Local.LossFactor
public import YangMillsGlobal.Frozen.Setting.IsYMFlowOn
public import YangMillsGlobal.Frozen.Setting.Curvature
public import YangMillsGlobal.Frozen.Setting.CovDivCurvature
public import YangMillsGlobal.Frozen.Setting.TwoFormNorm
public import YangMillsGlobal.Frozen.Heat.IsClassicalSolOn
public import YangMillsGlobal.Frozen.Heat.CovLap
public import YangMillsGlobal.Frozen.CurvNorm.CovariantDerivativeWords
public import YangMillsGlobal.Frozen.CurvNorm.TwoFormDerivativeWord
public import YangMillsGlobal.Frozen.CurvNorm.CurvNorm
public import YangMillsGlobal.Heat.BackwardRegularity
public import YangMillsGlobal.Heat.IteratedCovariantKernelComparison

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import YangMillsGlobal.Frozen.InvNorm.CovDTwoForm
import YangMillsGlobal.Heat.CovariantGradientLocalization
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.Heat.CurvatureNormTransfers
import YangMillsGlobal.Heat.HigherCovariantCommutation
import YangMillsGlobal.Heat.PointwiseKernelBounds
import YangMillsGlobal.Heat.PositiveTimeEvolution
import YangMillsGlobal.Heat.ScalarTerminalCurvatureControl
import YangMillsGlobal.LocalTheory.WeightedSchauder
import YangMillsGlobal.Prelim.CovariantCommutators
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.Bracket
import YangMillsGlobal.YMFlow.Curvature2d
import YangMillsGlobal.YMFlow.FlatHeat.Semigroup
import YangMillsGlobal.YMFlow.FlowCalculus
import YangMillsGlobal.YMFlow.RoughBackgroundCurvatureNormComparison
import YangMillsGlobal.YMFlow.RoughComparison

/-!
# Positive-window curvature bounds

Internal helpers for issue #105, from `Yang-Mills_Global.tex` revision `54eeb35`,
L4425–4441, L8414–8432, and the footnote at L10669.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## `lemma:curvature-pointwise-in-time-bound` for `k ≥ 1` (L8414–8432) -/

/-- Internal (L8423–8424, `lemma:curvature-equation` in d = 2): on every positive slab
`[a, b] ⊆ (0, T]` the component `F₀₁` of the curvature of a Yang–Mills flow is a classical
solution of `(∂_t − Δ_B) F₀₁ = 0` with the adjoint action. Proof: `contDiffOn_curvature`
(`YMFlow/FlowCalculus`) and `IsYMFlowOn.hasDerivAt_curvature` (`YMFlow/Curvature2d`), exactly
the two lines `hFsmooth`, `hF` of `curvature_eq_integral_isCovHeatKernel_bracket`
(`Heat/CurvatureHeatEvolution`), after restricting `hB` to `Icc a b`. About 15 lines. -/
theorem isClassicalSolOn_curvature01 (S : YMHSetting n 𝔤 V) {a b T : ℝ} (ha : 0 < a)
    (hab : a < b) (hb : b ≤ T) {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) :
    IsClassicalSolOn (fun r => covLap S.bracket (B r)) (Icc a b)
      (fun r z => curvature S (B r) z 0 1) := by
  have hsub : Icc a b ⊆ Ioc (0 : ℝ) T :=
    fun r hr => ⟨ha.trans_le hr.1, hr.2.trans hb⟩
  have hslab : IsYMFlowOn S (Icc a b) B :=
    ⟨hB.1.mono (prod_mono hsub Subset.rfl),
      fun r hr z => hB.2 r (interior_mono hsub hr) z⟩
  refine ⟨contDiffOn_curvature S hab (m := (⊤ : ℕ∞)) (by simpa using hslab.1), ?_⟩
  exact fun r hr z => hslab.hasDerivAt_curvature hr z

private theorem curvatureWordCount (k : ℕ) :
    (covariantDerivativeWords k).length = 2 ^ k := by
  have h (L : List (List (Fin 2))) :
      (L.flatMap (fun w => [0 :: w, 1 :: w])).length = 2 * L.length := by
    induction L with
    | nil => rfl
    | cons w L ih =>
      simp only [List.flatMap_cons, List.length_cons, List.length_append, List.length_nil, ih]
      omega
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [covariantDerivativeWords, h, ih, pow_succ, Nat.mul_comm]

section GenericAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem isClassicalSolOn_restrict_Icc {L : ℝ → (Torus2 → E) → Torus2 → E}
    {s a b t : ℝ} {u : ℝ → Torus2 → E} (hu : IsClassicalSolOn L (Icc s t) u)
    (hsa : s ≤ a) (hbt : b ≤ t) : IsClassicalSolOn L (Icc a b) u := by
  have hsub : Icc a b ⊆ Icc s t := Icc_subset_Icc hsa hbt
  exact ⟨hu.1.mono (prod_mono hsub Subset.rfl),
    fun r hr x => hu.2 r (interior_mono hsub hr) x⟩

private theorem norm_le_of_isClassicalSolOn_covLap (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E)
    (hskew : ∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w))
    {s t : ℝ} (hst : s ≤ t) {B : ℝ → Torus2 → OneFormVal 𝔤} {u : ℝ → Torus2 → E}
    (hBs : ∀ r ∈ Ioo s t, ContDiff ℝ 1 (B r ∘ torusProj))
    (hu : IsClassicalSolOn (fun r => covLap act (B r)) (Icc s t) u)
    {M : ℝ} (hM : ∀ z, ‖u s z‖ ≤ M) (x : Torus2) : ‖u t x‖ ≤ M := by
  obtain ⟨U, -, hU, hUc⟩ := Proofs.kernel_bundle_classical hst hu
  let nrm : C(E, ℝ) := ⟨fun v => ‖v‖, continuous_norm⟩
  have hdom := Proofs.norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap act hskew hst hBs hUc x
  have hmono := Proofs.pointwise_flatHeat_mono (Real.toNNReal (t - s))
    (f := nrm.comp (U s)) (g := ContinuousMap.const Torus2 M) (fun y => by
      change ‖U s y‖ ≤ M
      rw [congrFun (hU s ⟨le_rfl, hst⟩) y]
      exact hM y) x
  rw [flatHeatEvolution_const] at hmono
  rw [← congrFun (hU t ⟨hst, le_rfl⟩) x]
  exact hdom.trans hmono

/-- Internal (L4425–4441, the proof of `eq:higher-order-pB-ptwise-bd`, for an arbitrary
classical solution instead of a kernel column): for a classical solution `u` of the covariant
heat equation on `[s, t] ⊆ (0, T]` with `‖u(s)‖_∞ ≤ M`,
`Σ_{|w| = k} |∇^w u(t, x)| ≤ C (1 + N)^k M (t − s)^{−k/2}`, `N` the all-order curvature
control on `[s, t]`, `C = C(k)` (independent of `S`, `act`, `B`, `u`).
Proof (the proof of `Proofs.exists_covariantWordEnergy_isCovHeatKernel_le` with the kernel
column replaced by `u`):
1. `Proofs.exists_terminal_window_scalarWordCurvatureRate_le` gives `a ∈ [(s+t)/2, t)` with
   `t − a = (t − s)/(2(1+N)²)` and curvature-rate integral `≤ k` on `[a, t]`;
2. `Proofs.weightedCovariantWordEnergy_le_flatHeat` on `[a, t]` plus the top term of the
   weighted sum: `(t−a)^k/k! · E_k(t, x) ≤ e^{2·4^k(k+1)k} ∫ K_{t−a}(x − y) ‖u(a, y)‖² dy`;
3. `‖u(a, y)‖ ≤ M` by the diamagnetic comparison
   `norm_le_flatHeatEvolution_of_isClassicalSolOn_covLap` (`Heat/PointwiseKernelBounds`)
   on `[s, a]` and `integral_torusHeatKernel`;
   so `E_k(t, x) ≤ k! e^R M² (2(1+N)²)^k (t − s)^{−k}`;
4. `Σ_{|w|=k} |∇^w u| ≤ √(2^k) √E_k` (Cauchy–Schwarz over the `2^k` words,
   `norm_sq_covariantDerivativeWord_le_energy`).
Proof note: the diamagnetic lemma takes `u : ℝ → C(Torus2, E)` and `hB : ∀ r ∈ Ioo s a,
ContDiff ℝ 1 (B r ∘ torusProj)`; wrap `u r` as a continuous map on `[s, a]` (continuity from
`hu.1` through `torusProj`) and restrict `hu` to `Icc s a` (interior of `Icc s a` lies in that of
`Icc s t`). The `M`-bound of the flat evolution needs the flat kernel's positivity and mass one.
No `t − s ≤ 1` is needed. About 120–180 lines. -/
theorem exists_sum_norm_covariantDerivativeWord_le_of_isClassicalSolOn (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E),
      (∀ X Y v, act (S.bracket X Y) v = act X (act Y v) - act Y (act X v)) →
      (∀ X v w, inner ℝ (act X v) w = -inner ℝ v (act X w)) →
      ∀ {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Ioc 0 T) B →
      0 < s → s < t → t ≤ T →
      ∀ {u : ℝ → Torus2 → E}, IsClassicalSolOn (fun r => covLap act (B r)) (Icc s t) u →
      ∀ {M : ℝ}, (∀ z, ‖u s z‖ ≤ M) → ∀ x : Torus2,
      ((covariantDerivativeWords k).map fun w =>
        ‖covariantDerivativeWord act (B t) (u t) w x‖).sum ≤
        C * (1 + scalarTerminalWordCurvatureControl S act B s t k) ^ k * M /
          Real.sqrt (t - s) ^ k := by
  let R : ℝ := 2 * (4 : ℝ) ^ k * (k + 1 : ℝ) * k
  let D : ℝ := Real.sqrt ((2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp R)
  have hFac : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨(2 : ℝ) ^ k * D, by positivity, ?_⟩
  intro S act hact hskew s t T B hB hs hst ht u hu M hM x
  let d := t - s
  let N := scalarTerminalWordCurvatureControl S act B s t k
  let A := 1 + N
  let J := covariantWordEnergy act (B t) (u t) k x
  obtain ⟨hN, a, -, hat, hsa, hLen, hSmall⟩ :=
    Proofs.exists_terminal_window_scalarWordCurvatureRate_le S act hB hs hst ht k
  let δ := t - a
  have hd : 0 < d := sub_pos.mpr hst
  have hδ : 0 < δ := sub_pos.mpr hat
  have hA : 0 < A := by dsimp only [A, N]; positivity
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM (0 : Torus2))
  have ha (z : Torus2) : ‖u a z‖ ≤ M :=
    norm_le_of_isClassicalSolOn_covLap act hskew hsa.1.le
      (fun r hr => (contDiff_torusLift_slice (f := B) hB.1
        ⟨hs.trans hr.1, hr.2.le.trans (hat.le.trans ht)⟩).of_le (by simp))
      (isClassicalSolOn_restrict_Icc hu le_rfl hat.le) hM z
  let L := 2 * (4 : ℝ) ^ k * (k + 1 : ℝ) *
    ∫ r in a..t, ∑ i ∈ Finset.range k, Real.sqrt (r - a) ^ i * scalarWordCurvatureSup S act B i r
  have hLR : L ≤ R := mul_le_mul_of_nonneg_left hSmall (by positivity)
  have hTop : δ ^ k / (k.factorial : ℝ) * J ≤
      weightedCovariantWordEnergy act (B t) (u t) δ k x :=
    Finset.single_le_sum
      (f := fun j => δ ^ j / (j.factorial : ℝ) * covariantWordEnergy act (B t) (u t) j x)
      (fun j _ => mul_nonneg (div_nonneg (pow_nonneg hδ.le _) (by positivity))
        (Proofs.covariantWordEnergy_nonneg act (B t) (u t) j x))
      (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hLoc : δ ^ k / (k.factorial : ℝ) * J ≤ Real.exp L *
      (∫ z, torusHeatKernel δ (x - z) * ‖u a z‖ ^ 2) :=
    hTop.trans
      (Proofs.weightedCovariantWordEnergy_le_flatHeat S act hact hskew
        (hs.trans hsa.1) hat ht hB (isClassicalSolOn_restrict_Icc hu hsa.1.le le_rfl) k x)
  have huC : Continuous (u a) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := u) hu.1 ⟨hsa.1.le, hsa.2⟩).continuous
  have hK : Continuous (fun z : Torus2 => torusHeatKernel δ (x - z)) :=
    (continuous_torusHeatKernel hδ).comp (continuous_const.sub continuous_id)
  have hI : (∫ z, torusHeatKernel δ (x - z) * ‖u a z‖ ^ 2) ≤ M ^ 2 := calc
    _ ≤ ∫ z, torusHeatKernel δ (x - z) * M ^ 2 := by
      refine integral_mono
        ((hK.mul (huC.norm.pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _))
        ((hK.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
      intro z
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (ha z) 2)
        (torusHeatKernel_pos hδ _).le
    _ = _ := by
      rw [integral_mul_const, integral_sub_left_eq_self (torusHeatKernel δ) volume x,
        integral_torusHeatKernel hδ, one_mul]
  have hBound : δ ^ k / (k.factorial : ℝ) * J ≤ Real.exp R * M ^ 2 :=
    (hLoc.trans (mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hLR) (sq_nonneg _))
  have hWpos : 0 < δ ^ k / (k.factorial : ℝ) := by positivity
  have hSq : J ≤ (D * A ^ k * M / Real.sqrt d ^ k) ^ 2 := calc
    _ ≤ Real.exp R * M ^ 2 / (δ ^ k / (k.factorial : ℝ)) :=
      (le_div_iff₀ hWpos).mpr (by simpa only [mul_comm J] using hBound)
    _ = _ := by
      change δ = d / (2 * A ^ 2) at hLen
      have hsquare (z : ℝ) : (z ^ k) ^ 2 = (z ^ 2) ^ k := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hLen, div_pow, mul_pow, div_pow, mul_pow, mul_pow, show D ^ 2 =
        (2 : ℝ) ^ k * (k.factorial : ℝ) * Real.exp R from Real.sq_sqrt (by positivity),
        hsquare A, hsquare (Real.sqrt d), Real.sq_sqrt hd.le]
      field_simp [ne_of_gt hd, ne_of_gt hA, ne_of_gt hFac]
  have hword (w : List (Fin 2)) (hw : w ∈ covariantDerivativeWords k) :
      ‖covariantDerivativeWord act (B t) (u t) w x‖ ≤ D * A ^ k * M / Real.sqrt d ^ k := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have h := Proofs.norm_sq_covariantDerivativeWord_le_energy act (B t) (u t) x w
    rw [Proofs.mem_covariantDerivativeWords_iff.mp hw] at h
    exact h.trans hSq
  change _ ≤ (2 : ℝ) ^ k * D * A ^ k * M / Real.sqrt d ^ k
  calc
    _ ≤ ((covariantDerivativeWords k).map (fun _ => D * A ^ k * M / Real.sqrt d ^ k)).sum :=
      List.sum_le_sum hword
    _ = _ := by
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul, curvatureWordCount,
        Nat.cast_pow, Nat.cast_ofNat]
      ring

end GenericAction

/-- Internal (L8423–8429, real-valued form of the `k`-th estimate): for a Yang–Mills flow on
`(0, T]` and `t ∈ (0, T]`,
`Σ_{|w|=k} |∇^w F₀₁(t, x)| ≤ C (1 + 4‖ad‖ 𝓕_{T,k−1})^k · 2 t⁻¹ 𝓕_{T,0} · (t/2)^{−k/2}`,
stated with the real control and a bound `M` for `‖F₀₁(t/2)‖_∞`.
Proof: `exists_sum_norm_covariantDerivativeWord_le_of_isClassicalSolOn` with `act = S.bracket`
(`YMHSetting.bracket_act`, `YMHSetting.inner_bracket_left`), `s = t/2` and
`isClassicalSolOn_curvature01`. About 15 lines. -/
theorem exists_sum_norm_covariantDerivativeWord_curvature01_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → 0 < t → t ≤ T →
      ∀ {M : ℝ}, (∀ z, ‖curvature S (B (t / 2)) z 0 1‖ ≤ M) → ∀ x : Torus2,
      ((covariantDerivativeWords k).map fun w =>
          ‖covariantDerivativeWord S.bracket (B t) (fun z => curvature S (B t) z 0 1) w x‖).sum ≤
        C * (1 + scalarTerminalWordCurvatureControl S S.bracket B (t / 2) t k) ^ k * M /
          Real.sqrt (t / 2) ^ k := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_sum_norm_covariantDerivativeWord_le_of_isClassicalSolOn
      (E := 𝔤) (𝔤 := 𝔤) (n := n) (V := V) k
  refine ⟨C, hC, ?_⟩
  intro S T t B hB ht htT M hM x
  have hs : 0 < t / 2 := by positivity
  have hst : t / 2 < t := by linarith
  have h := hbound S S.bracket S.bracket_act S.inner_bracket_left hB hs hst htT
    (isClassicalSolOn_curvature01 S hs hst htT hB) hM x
  rwa [show t - t / 2 = t / 2 by ring] at h

/-- The `k + 1` case of the reviewed candidate `curvature_pointwise_in_time_bound`
(`lemma:curvature-pointwise-in-time-bound`, L8414–8432), text identical to the candidate with
`k + 1` for `k` (`(k + 1) - 1 = k`). Together with the proved `k = 0` case
(`iSup_twoFormNorm_curvature_le_inv_mul_curvNorm`, `LocalTheory/WeightedSchauder`) it gives the
frozen `curvature_pointwise_in_time_bound` by `cases k`.
Assembly (ENNReal, about 100 lines):
* left side: `twoFormNorm_twoFormDerivativeWord_curvature` rewrites each summand to
  `⨆ x, ofReal ‖∇^w F₀₁(t, x)‖`; the sum of suprema is at most `2^{k+1}` times the supremum of
  the sum (or bound each word by the sum); then
  `exists_sum_norm_covariantDerivativeWord_curvature01_le`;
* `M`: if `X := ⨆ z, ofReal ‖F₀₁(t/2, z)‖ = ⊤` impossible (continuity on 𝕋²); take
  `M = X.toReal`, and `X ≤ ofReal (t/2)⁻¹ · 𝓕_{T,0}` by
  `iSup_twoFormNorm_curvature_le_inv_mul_curvNorm` at `t/2` (`LocalTheory/WeightedSchauder`);
* control: `ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn`
  (`Heat/ScalarTerminalCurvatureControl`, on `main`) with `s = t/2`, then
  `curvNorm_mono_interval` (`[t/2, t] ⊆ [0, T]`) and
  `1 + c x ≤ max 1 c · (1 + x)`;
* `0 · ⊤`: if `𝓕_{T,0} = 0` the `k = 0` case gives `F ≡ 0` on `(0, T]`, so the left side is
  `0` (`covariantDerivativeWord` of the zero function); if `𝓕_{T,0} ≠ 0` and `𝓕_{T,k} = ⊤`
  the right side is `⊤` (`C > 0`);
* powers: `(t/2)^{−(k+1)/2} · 2 t⁻¹ = 2^{(k+3)/2} t^{−(1+(k+1)/2)}`.
The hypothesis `T ≤ 1/128` is not used (the energy route needs no `t − s ≤ 1`). -/
theorem curvature_pointwise_in_time_bound_succ (S : YMHSetting n 𝔤 V) (k : ℕ) :
    ∃ C : ℝ, ∀ {T t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      0 < T → T ≤ 1 / 128 → IsYMFlowOn S (Ioc 0 T) B → t ∈ Ioc (0 : ℝ) T →
      ((covariantDerivativeWords (k + 1)).map fun w =>
          ⨆ x : Torus2, ENNReal.ofReal
            (twoFormNorm (twoFormDerivativeWord S B (fun s => curvature S (B s)) w t x))).sum ≤
        ENNReal.ofReal C * curvNorm S B (fun s => curvature S (B s)) 0 T 0 *
          (1 + curvNorm S B (fun s => curvature S (B s)) 0 T (k + 1 - 1)) ^ (k + 1) *
          ENNReal.ofReal (t ^ (-(1 + ((k + 1 : ℕ) : ℝ) / 2))) := by
  let j := k + 1
  let q : ℝ := 1 + (j : ℝ) / 2
  let c : ℝ := 4 * ‖S.bracket.toContinuousBilinearMap‖
  let D := max 1 c
  obtain ⟨C, hC, hbound⟩ :=
    exists_sum_norm_covariantDerivativeWord_curvature01_le (𝔤 := 𝔤) (n := n) (V := V) j
  refine ⟨(2 : ℝ) ^ j * C * D ^ j * (2 : ℝ) ^ q, ?_⟩
  intro T t B _hT _hsmall hB ht
  let s := t / 2
  let F := fun r => curvature S (B r)
  let F₀ := curvNorm S B F 0 T 0
  let Fₖ := curvNorm S B F 0 T k
  let X := ⨆ z : Torus2, ENNReal.ofReal ‖F s z 0 1‖
  let M := X.toReal
  let N := scalarTerminalWordCurvatureControl S S.bracket B s t j
  let Q := (Real.sqrt s ^ j)⁻¹
  have hs : 0 < s := div_pos ht.1 (by norm_num)
  have hst : s < t := by dsimp only [s]; linarith [ht.1]
  have hsol := isClassicalSolOn_curvature01 S hs hst ht.2 hB
  have hcont : Continuous (fun z => F s z 0 1) := continuous_of_continuous_comp_torusProj
    (contDiff_torusLift_slice (f := fun r z => F r z 0 1)
      hsol.1 (left_mem_Icc.mpr hst.le)).continuous
  obtain ⟨U, hU⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hX : X ≠ ⊤ := (lt_of_le_of_lt (b := ENNReal.ofReal U)
    (iSup_le fun z => ENNReal.ofReal_le_ofReal (hU z (mem_univ _))) ENNReal.ofReal_lt_top).ne
  have hM (z : Torus2) : ‖F s z 0 1‖ ≤ M :=
    (ENNReal.ofReal_le_iff_le_toReal hX).mp (le_iSup (fun z => ENNReal.ofReal ‖F s z 0 1‖) z)
  have hMbound : ENNReal.ofReal M ≤ ENNReal.ofReal s⁻¹ * F₀ := by
    rw [ENNReal.ofReal_toReal hX]
    simpa only [X, F, F₀, twoFormNorm_curvature_eq_norm] using
      iSup_twoFormNorm_curvature_le_inv_mul_curvNorm S hB ⟨hs, hst.le.trans ht.2⟩
  have hN : 0 ≤ N :=
    (Proofs.exists_terminal_window_scalarWordCurvatureRate_le S S.bracket hB hs hst ht.2 j).1
  have hControl : ENNReal.ofReal N ≤ ENNReal.ofReal c * Fₖ :=
    (ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
      S S.bracket hB hs hst ht.2 j).trans
      (mul_le_mul_of_nonneg_left (curvNorm_mono_interval S B F hs.le ht.2 k) zero_le)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hD₁ : (1 : ℝ≥0∞) ≤ ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_max_left 1 c)
  have hGain : ENNReal.ofReal (1 + N) ≤ ENNReal.ofReal D * (1 + Fₖ) := by
    rw [ENNReal.ofReal_add zero_le_one hN, ENNReal.ofReal_one, mul_add, mul_one]
    exact add_le_add hD₁
      (hControl.trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (le_max_right 1 c)) zero_le))
  have hQ : s⁻¹ * Q = (2 : ℝ) ^ q * t ^ (-q) := calc
    _ = (s * s ^ ((j : ℝ) / 2))⁻¹ := by
      dsimp only [Q]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le, ← mul_inv,
        show (1 / 2 : ℝ) * j = (j : ℝ) / 2 by ring]
    _ = s ^ (-q) := by
      rw [Real.rpow_neg hs.le, mul_comm s, ← Real.rpow_add_one hs.ne',
        show (j : ℝ) / 2 + 1 = q from add_comm _ _]
    _ = _ := by
      rw [show s = t / 2 from rfl, Real.div_rpow ht.1.le (by norm_num),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, inv_inv, mul_comm]
  let W := covariantDerivativeWords j
  let dn := fun w x =>
    ‖covariantDerivativeWord S.bracket (B t) (fun z => F t z 0 1) w x‖
  let P := ENNReal.ofReal C * (ENNReal.ofReal D * (1 + Fₖ)) ^ j *
    (ENNReal.ofReal s⁻¹ * F₀) * ENNReal.ofReal Q
  have hword (w : List (Fin 2)) (hw : w ∈ W) (x : Torus2) :
      ENNReal.ofReal (dn w x) ≤ P := by
    have hsingle : dn w x ≤ (W.map fun v => dn v x).sum := by
      refine List.single_le_sum (fun r hr => ?_) _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      exact norm_nonneg _
    have hreal : dn w x ≤ C * (1 + N) ^ j * M * Q := by
      apply hsingle.trans
      simpa only [F, N, s, Q, div_eq_mul_inv] using hbound S hB ht.1 ht.2 hM x
    apply (ENNReal.ofReal_le_ofReal hreal).trans
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left' hGain j) zero_le)
        hMbound zero_le zero_le) zero_le
  change (W.map fun w => ⨆ x : Torus2, ENNReal.ofReal
      (twoFormNorm (twoFormDerivativeWord S B F w t x))).sum ≤ _
  calc
    _ ≤ (W.map fun _ => P).sum := List.sum_le_sum fun w hw => iSup_le fun x => by
      rw [twoFormNorm_twoFormDerivativeWord_curvature]
      exact hword w hw x
    _ = ENNReal.ofReal ((2 : ℝ) ^ j) * P := by
      rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
      change ((covariantDerivativeWords j).length : ℝ≥0∞) * P = _
      rw [curvatureWordCount, ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    _ = _ := by
      calc
        _ = (ENNReal.ofReal ((2 : ℝ) ^ j) * ENNReal.ofReal C * ENNReal.ofReal D ^ j) *
              F₀ * (1 + Fₖ) ^ j * (ENNReal.ofReal s⁻¹ * ENNReal.ofReal Q) := by
          dsimp only [P]
          rw [mul_pow]
          ac_rfl
        _ = _ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hs.le), hQ, ← ENNReal.ofReal_pow hD.le]
          change _ = ENNReal.ofReal ((2 : ℝ) ^ j * C * D ^ j * (2 : ℝ) ^ q) *
            F₀ * (1 + Fₖ) ^ j * ENNReal.ofReal (t ^ (-q))
          repeat rw [ENNReal.ofReal_mul (by positivity)]
          ac_rfl

/-! ## Curvature weights from a finite loss factor (F-78a, H2) -/

private theorem ofReal_norm_curvature01_le_earlier_sup
    (S : YMHSetting n 𝔤 V) {s t T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Ioc 0 T) B) (hs : 0 < s) (hst : s < t) (ht : t ≤ T) (x : Torus2) :
    ENNReal.ofReal ‖curvature S (B t) x 0 1‖ ≤
      ⨆ z : Torus2, ENNReal.ofReal ‖curvature S (B s) z 0 1‖ := by
  let X := ⨆ z : Torus2, ENNReal.ofReal ‖curvature S (B s) z 0 1‖
  change _ ≤ X
  rcases eq_top_or_lt_top X with hX | hX
  · rw [hX]
    exact le_top
  refine (ENNReal.ofReal_le_iff_le_toReal hX.ne).mpr ?_
  exact norm_le_of_isClassicalSolOn_covLap S.bracket S.inner_bracket_left hst.le
    (fun r hr => (contDiff_torusLift_slice (f := B) hB.1
      ⟨hs.trans hr.1, hr.2.le.trans ht⟩).of_le (by simp))
    (isClassicalSolOn_curvature01 S hs hst ht hB)
    (fun z => (ENNReal.ofReal_le_iff_le_toReal hX.ne).mp (le_iSup
      (fun z : Torus2 => ENNReal.ofReal ‖curvature S (B s) z 0 1‖) z)) x

/-- Internal (H2; the footnote at L10669, stated there without proof; finding F-78a): for a
Yang–Mills flow `B` with `Λ_T(F_B) < ∞` (`C₀ ≥ 0`), the initial-class curvature weights hold with
`w = 2κ` in place of `κ`: `sup t^{(1+w)/2} |F_B| < ∞` and `sup t^{(2+w)/2} |∇_B^* F_B| < ∞`.
Route (2D): `F_B = f dx¹∧dx²` with `(∂_t − Δ_B) f = 0`, so `t ↦ ‖F_B(t)‖_∞` is non-increasing
(Kato / maximum principle), and `‖F_B(t)‖_∞ ∫_0^t s^{−(1−w)/2} ds ≤ ‖t^{−(1−w)/2} F_B‖_{L¹L^∞}`;
for `∇_B F_B`, Gronwall with `∫_0^T ‖F_B‖_∞ < ∞` and the `j = 1` terms of
`𝓕_{T,1}(t^{−(1−w)/2} F_B)`; finally `|∇_B^* F_B| ≤ |∇_B F_B|`. -/
theorem curvature_weights_of_lossFactor_lt_top (S : YMHSetting n 𝔤 V) {C₀ ϰ T : ℝ}
    {A₀ : TestDual (OneFormVal 𝔤)} {B : ℝ → Torus2 → OneFormVal 𝔤} (hC₀ : 0 ≤ C₀)
    (hB : IsYMFlowFrom S (kappaOf ϰ) T A₀ B) (hΛ : lossFactor S C₀ ϰ T B < ⊤) :
    (∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
        t ^ ((1 + roughDataWeightOf ϰ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C) ∧
      ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x : Torus2,
        t ^ ((2 + roughDataWeightOf ϰ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C := by
  let a : ℝ := -(1 - roughDataWeightOf ϰ) / 2
  let b : ℝ := 1 + a
  let F := fun r => curvature S (B r)
  let G := fun r x i j => (r ^ a) • F r x i j
  let F₀ := curvNorm S B F 0 T 0
  let Z := twoFormL1LinfNorm G 0 T
  have hflow := hB.2.1
  have hT := hB.1
  let P := 1 + curvNorm S B F 0 T 100 + ENNReal.ofReal (T ^ (-a)) * curvNorm S B G 0 T 1
  have haT : -a = (1 - roughDataWeightOf ϰ) / 2 := by dsimp only [a]; ring
  have hPΛ : P ^ (100 : ℕ) ≤ lossFactor S C₀ ϰ T B := by
    unfold lossFactor
    change P ^ (100 : ℕ) ≤ gronwallFactor C₀ F 0 T * _
    rw [show (1 + curvNorm S B F 0 T 100 +
        ENNReal.ofReal (T ^ ((1 - roughDataWeightOf ϰ) / 2)) * curvNorm S B G 0 T 1) =
        P from by simp only [P, haT]]
    exact by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (one_le_gronwallFactor hC₀ F 0 T)
        (zero_le : (0 : ℝ≥0∞) ≤ P ^ (100 : ℕ)))
  have hP₁ : 1 ≤ P := (le_self_add : (1 : ℝ≥0∞) ≤ 1 + _).trans le_self_add
  have hP : P < ⊤ := (le_self_pow₀ hP₁ (by norm_num : 100 ≠ (0 : ℕ))).trans_lt (hPΛ.trans_lt hΛ)
  have hF₀ : F₀ ≠ ⊤ := ((curvNorm_mono_k S B F 0 T (by decide : 0 ≤ 100)).trans_lt
    ((le_add_self.trans le_self_add : curvNorm S B F 0 T 100 ≤ P).trans_lt hP)).ne
  have hG : curvNorm S B G 0 T 1 ≠ ⊤ := by
    intro heq
    have hprod : ENNReal.ofReal (T ^ (-a)) * curvNorm S B G 0 T 1 ≤ P := le_add_self
    rw [heq, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'] at hprod
    exact (not_le_of_gt hP) hprod
  have hZ : Z ≠ ⊤ := ((twoFormL1LinfNorm_le_curvNorm S B G 0 T 1).trans_lt hG.lt_top).ne
  let L := min 1 ((1 / 2 : ℝ) ^ a)
  let m := L / 2
  have hL : 0 < L := lt_min zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  have hm : 0 < m := by dsimp only [m]; positivity
  let U := Z.toReal / m
  have hU₀ : 0 ≤ U := div_nonneg ENNReal.toReal_nonneg hm.le
  have hU (t : ℝ) (ht : t ∈ Ioc 0 T) (x : Torus2) :
      t ^ b * ‖F t x 0 1‖ ≤ U := by
    have ht₂ : 0 < t / 2 := div_pos ht.1 (by norm_num)
    have hrpow (r : ℝ) (hr : r ∈ Ico (t / 2) t) : L * t ^ a ≤ r ^ a := by
      by_cases ha : 0 ≤ a
      · calc
          _ ≤ (1 / 2 : ℝ) ^ a * t ^ a :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht.1.le _)
          _ = (t / 2) ^ a := by rw [← Real.mul_rpow (by norm_num) ht.1.le]; congr 1; ring
          _ ≤ _ := Real.rpow_le_rpow ht₂.le hr.1 ha
      · calc
          _ ≤ 1 * t ^ a :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht.1.le _)
          _ = t ^ a := one_mul _
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos (ht₂.trans_le hr.1) hr.2.le (le_of_not_ge ha)
    have hnorm (r : ℝ) (hr : 0 < r) (z : Torus2) :
        twoFormNorm (G r z) = r ^ a * ‖F r z 0 1‖ := by
      let v := r ^ a * ‖F r z 0 1‖
      have hv : 0 ≤ v := mul_nonneg (Real.rpow_nonneg hr.le _) (norm_nonneg _)
      change twoFormNorm (fun i j => (r ^ a) • curvature S (B r) z i j) = v
      unfold twoFormNorm
      simp only [Fin.sum_univ_two, curvature_self, curvature_swap S (B r) z 0 1, mul_zero,
        norm_zero, norm_smul, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hr.le a)]
      change Real.sqrt ((1 / 2) * (0 ^ 2 + v ^ 2 + (v ^ 2 + 0 ^ 2))) = v
      rw [show (1 / 2 : ℝ) * (0 ^ 2 + v ^ 2 + (v ^ 2 + 0 ^ 2)) = v ^ 2 by ring,
        Real.sqrt_sq hv]
    have hlow : ENNReal.ofReal (m * (t ^ b * ‖F t x 0 1‖)) ≤ Z := calc
      _ = ∫⁻ _ in Ico (t / 2) t, ENNReal.ofReal (L * t ^ a * ‖F t x 0 1‖) := by
        rw [setLIntegral_const, Real.volume_Ico, show t - t / 2 = t / 2 by ring,
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hL.le (Real.rpow_nonneg ht.1.le a))
            (norm_nonneg (F t x 0 1)))]
        congr 1
        dsimp only [m, b]
        rw [add_comm 1 a, Real.rpow_add_one ht.1.ne']
        ring
      _ ≤ ∫⁻ r in Ico (t / 2) t, ⨆ z : Torus2, ENNReal.ofReal (twoFormNorm (G r z)) := by
        refine setLIntegral_mono' measurableSet_Ico fun r hr => ?_
        have hr₀ := ht₂.trans_le hr.1
        simp only [hnorm r hr₀, ENNReal.ofReal_mul (Real.rpow_nonneg hr₀.le a)]
        rw [← ENNReal.mul_iSup]
        calc
          _ ≤ ENNReal.ofReal (r ^ a * ‖F t x 0 1‖) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hrpow r hr) (norm_nonneg _))
          _ ≤ _ := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr₀.le a)]
            exact mul_le_mul_of_nonneg_left
              (ofReal_norm_curvature01_le_earlier_sup S hflow hr₀ hr.2 ht.2 x) zero_le
      _ ≤ Z := lintegral_mono_set fun r hr => ⟨ht₂.le.trans hr.1, hr.2.le.trans ht.2⟩
    exact (le_div_iff₀ hm).mpr (by
      rw [mul_comm]
      exact (ENNReal.ofReal_le_iff_le_toReal hZ).mp hlow)
  have hb : b = (1 + roughDataWeightOf ϰ) / 2 := by dsimp only [b, a]; ring
  refine ⟨⟨U, fun t ht x => ?_⟩, ?_⟩
  · rw [twoFormNorm_curvature_eq_norm, ← hb]
    exact hU t ht x
  obtain ⟨C, hC, hbound⟩ :=
    exists_sum_norm_covariantDerivativeWord_curvature01_le (𝔤 := 𝔤) (n := n) (V := V) 1
  let c := 4 * ‖S.bracket.toContinuousBilinearMap‖
  let K := c * F₀.toReal
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  refine ⟨C * (1 + K) * U * (2 : ℝ) ^ (b + 1 / 2), ?_⟩
  intro t ht x
  let s := t / 2
  let N := scalarTerminalWordCurvatureControl S S.bracket B s t 1
  have hs : 0 < s := div_pos ht.1 (by norm_num)
  have hst : s < t := by dsimp only [s]; linarith [ht.1]
  have hN : N ≤ K := by
    have hControl : ENNReal.ofReal N ≤ ENNReal.ofReal c * F₀ :=
      (ofReal_scalarTerminalWordCurvatureControl_le_curvNorm_of_isYMFlowOn
        S S.bracket hflow hs hst ht.2 1).trans
        (mul_le_mul_of_nonneg_left (curvNorm_mono_interval S B F hs.le ht.2 0) zero_le)
    have hfin : ENNReal.ofReal c * F₀ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF₀
    have h := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hControl
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h
  have hM (z : Torus2) : ‖F s z 0 1‖ ≤ U / s ^ b :=
    (le_div_iff₀ (Real.rpow_pos_of_pos hs _)).mpr (by
      rw [mul_comm]
      exact hU s ⟨hs, hst.le.trans ht.2⟩ z)
  have hsum := hbound S hflow ht.1 ht.2 hM x
  have hdiv : ‖covDivCurvature S (B t) x‖ ≤
      ((covariantDerivativeWords 1).map fun w =>
        ‖covariantDerivativeWord S.bracket (B t) (fun z => F t z 0 1) w x‖).sum := by
    change ‖covDivCurvature S (B t) x‖ ≤
      ‖covD S.bracket (B t) 0 (fun z => F t z 0 1) x‖ +
      (‖covD S.bracket (B t) 1 (fun z => F t z 0 1) x‖ + 0)
    rw [add_zero]
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [norm_covDivCurvature_sq]
    nlinarith [mul_nonneg (norm_nonneg (covD S.bracket (B t) 0 (fun z => F t z 0 1) x))
      (norm_nonneg (covD S.bracket (B t) 1 (fun z => F t z 0 1) x))]
  have hest : ‖covDivCurvature S (B t) x‖ ≤ C * (1 + K) * (U / s ^ b) / Real.sqrt s := by
    apply hdiv.trans
    refine (show _ ≤ C * (1 + N) * (U / s ^ b) / Real.sqrt s from by
      simpa only [pow_one] using hsum).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add_right hN 1) hC.le) (by positivity))
      (Real.sqrt_nonneg _)
  have hScale : s ^ b * Real.sqrt s * (2 : ℝ) ^ (b + 1 / 2) = t ^ (b + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hs, show s = t / 2 from rfl,
      Real.div_rpow ht.1.le (by norm_num), div_mul_cancel₀ _ (by positivity)]
  rw [show (2 + roughDataWeightOf ϰ) / 2 = b + 1 / 2 by rw [hb]; ring]
  calc
    _ ≤ t ^ (b + 1 / 2) * (C * (1 + K) * (U / s ^ b) / Real.sqrt s) :=
      mul_le_mul_of_nonneg_left hest (Real.rpow_nonneg ht.1.le _)
    _ = _ := by
      rw [← hScale]
      field_simp [ne_of_gt (Real.rpow_pos_of_pos hs b), ne_of_gt (Real.sqrt_pos.2 hs)]

section SchauderSourceControl

variable {n : ℕ} {𝔤 V E : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Internal (L8414–8432 and L8441–8448): the first-source covariant gradient control on a
positive window `[s, t] ⊆ (0, T]` is bounded by the order-one curvature norm on `[0, T]`.

Route: the first integral of `sourceCovariantGradientControlSq` is at most
`(2‖act‖)² ‖u^{1/2} F‖²_{L²L^∞}`, the `j = 0` `L²` term of `curvNorm`; the divergence term is at
most `2‖act‖ ‖u^{1/2} ∇F‖_{L¹L^∞}`, the `j = 1` `L¹` term. All suprema and integrals are over
`[s, t] ⊆ (0, T]` where `B` is smooth, so they are finite reals. The constant depends only on
`act`. -/
theorem schauderSourceGradientControl_le_curvNorm (S : YMHSetting n 𝔤 V)
    (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T s t : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤},
      IsYMFlowOn S (Ioc 0 T) B → 0 < s → s < t → t ≤ T →
      ENNReal.ofReal (Real.sqrt (1 + sourceCovariantGradientControlSq S act B s t)) ≤
        ENNReal.ofReal C * (1 + curvNorm S B (fun u => curvature S (B u)) 0 T 1) := by
  let c := 2 * ‖act.toContinuousBilinearMap‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  let C := 1 + 2 * c
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro T s t B hB hs hst ht
  let F := fun r => curvature S (B r)
  let X := curvNorm S B F 0 T 1
  change _ ≤ ENNReal.ofReal C * (1 + X)
  by_cases hX : X = ⊤
  · rw [hX, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC).ne']
    exact le_top
  have hsub : Icc s t ⊆ Ioc 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans ht⟩
  have hsub₀ : Icc s t ⊆ Icc 0 t := Icc_subset_Icc_left hs.le
  have hBslab := hB.1.mono (prod_mono hsub Subset.rfl)
  let f := fun r z => F r z 0 1
  let m := fun r => ⨆ z : Torus2, ‖f r z‖
  let P := fun r => ⨆ z : Torus2, ‖Proofs.curvatureHeatPotential S act (B r) z‖
  let d := fun r => ⨆ z : Torus2, ‖covDivCurvature S (B r) z‖
  let A := ∫ r in s..t, r * P r ^ 2
  let D := ∫ r in s..t, Real.sqrt r * (c * d r)
  let W := fun w r => weightedTwoFormSup S B F w (1 / 2) 0 r
  have hA₀ : 0 ≤ A := intervalIntegral.integral_nonneg hst.le fun r hr =>
    mul_nonneg (hs.le.trans hr.1) (sq_nonneg _)
  have hD₀ : 0 ≤ D := intervalIntegral.integral_nonneg_of_forall hst.le fun _ =>
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hc (Real.iSup_nonneg fun _ => norm_nonneg _))
  have hF := Proofs.contDiffOn_curvature_torusLift S hst (m := 1)
    (hBslab.of_le (by simp)) 0 1
  obtain ⟨M, -, hM⟩ := exists_bound_torusLift_slab (f := f) hF.continuousOn
  have hP₀ (r : ℝ) : 0 ≤ P r := Real.iSup_nonneg fun _ =>
    ContinuousLinearMap.opNorm_nonneg _
  have hP (r : ℝ) (hr : r ∈ Icc s t) : P r ≤ c * m r := by
    have hbdd : BddAbove (Set.range fun z => ‖f r z‖) :=
      ⟨M, Set.forall_mem_range.mpr (hM r hr)⟩
    exact ciSup_le fun z => (Proofs.norm_curvatureHeatPotential_le_component S act (B r) z).trans
      (mul_le_mul_of_nonneg_left (le_ciSup hbdd z) hc)
  -- The order-zero weighted L² term controls the curvature potential.
  have hA : ENNReal.ofReal (Real.sqrt A) ≤ ENNReal.ofReal c * X := by
    rw [Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hA₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (ENNReal.ofReal (c ^ 2) * ∫⁻ r in Icc 0 t, W [] r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        refine (ofReal_intervalIntegral_le_lintegral hst.le fun r hr =>
          mul_nonneg (hs.le.trans hr.1.le) (sq_nonneg (P r))).trans ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' measurableSet_Icc fun r hr => ?_).trans
          (lintegral_mono_set hsub₀)
        have hw : ENNReal.ofReal (Real.sqrt r * P r) ≤ ENNReal.ofReal c * W [] r := calc
          _ ≤ ENNReal.ofReal (Real.sqrt r * (c * m r)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hP r hr) (Real.sqrt_nonneg _))
          _ ≤ _ := by
            rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hc, mul_left_comm]
            unfold W weightedTwoFormSup
            simp only [sub_zero, ← Real.sqrt_eq_rpow]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (ofReal_iSup_norm_curvature01_le_iSup_twoFormNorm S (B r)) zero_le) zero_le
        have hsq : r * P r ^ 2 = (Real.sqrt r * P r) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hsub₀ hr).1]
        rw [hsq,
          ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (hP₀ r)),
          ENNReal.ofReal_pow hc, ENNReal.rpow_two, ← mul_pow]
        exact pow_le_pow_left' hw 2
      _ = ENNReal.ofReal c * (∫⁻ r in Icc 0 t, W [] r ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hc]
      _ ≤ ENNReal.ofReal c * curvNorm S B F 0 t 0 := by
        apply mul_le_mul_of_nonneg_left _ zero_le
        simp only [curvNorm, Finset.range_one, Finset.sum_singleton, covariantDerivativeWords,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_zero,
          zero_add]
        exact le_self_add
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((curvNorm_mono_interval S B F le_rfl ht 0).trans
          (curvNorm_mono_k S B F 0 T (Nat.zero_le 1))) zero_le
  -- Only one weighted derivative profile needs measurability to split the sum of integrals.
  have hW0 : AEMeasurable (W [0]) (volume.restrict (Icc s t)) := by
    apply aemeasurable_weightedTwoFormSup_of_continuousOn
    intro z
    change ContinuousOn (fun r =>
      twoFormNorm (covDTwoForm S.bracket (B r) 0 (curvature S (B r)) z)) (Icc s t)
    simp_rw [twoFormNorm_covDTwoForm_curvature_eq_norm S]
    have hDlift := Proofs.contDiffOn_covD_torusLift (u := f) S.bracket hst (m := 0)
      (hBslab.of_le (by simp)) (by simpa only [zero_add] using hF) 0
    have hDc := continuous_torusLift_slab
      (f := fun r z => covD S.bracket (B r) 0 (f r) z) hDlift.continuousOn
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hDc.comp (continuous_id.prodMk continuous_const)).norm
  have hDpt (r : ℝ) :
      ENNReal.ofReal (Real.sqrt r * (c * d r)) ≤ ENNReal.ofReal c * (W [0] r + W [1] r) := by
    rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hc, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [W, weightedTwoFormSup, sub_zero, ← Real.sqrt_eq_rpow, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((ofReal_iSup_le_iSup_ofReal _).trans
      (iSup_le fun z => ?_)) zero_le
    let g := fun j => ‖covD S.bracket (B r) j (f r) z‖
    have hnorm : ‖covDivCurvature S (B r) z‖ ≤ g 0 + g 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      rw [norm_covDivCurvature_sq]
      change g 0 ^ 2 + g 1 ^ 2 ≤ (g 0 + g 1) ^ 2
      nlinarith [mul_nonneg (show 0 ≤ g 0 from norm_nonneg _)
        (show 0 ≤ g 1 from norm_nonneg _)]
    refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    have hword (j : Fin 2) : ENNReal.ofReal (g j) ≤
        ⨆ x, ENNReal.ofReal (twoFormNorm (twoFormDerivativeWord S B F [j] r x)) := by
      change ENNReal.ofReal ‖covD S.bracket (B r) j (fun y => curvature S (B r) y 0 1) z‖ ≤ _
      rw [← twoFormNorm_covDTwoForm_curvature_eq_norm S (B r) j z]
      exact le_iSup (fun x => ENNReal.ofReal
        (twoFormNorm (twoFormDerivativeWord S B F [j] r x))) z
    exact add_le_add (hword 0) (hword 1)
  have hD : ENNReal.ofReal D ≤ ENNReal.ofReal c * X := calc
    _ ≤ ∫⁻ r in Icc s t, ENNReal.ofReal c * (W [0] r + W [1] r) := by
      refine (ofReal_intervalIntegral_le_lintegral hst.le fun _ _ =>
        mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hc
          (Real.iSup_nonneg fun _ => norm_nonneg _))).trans ?_
      exact setLIntegral_mono' measurableSet_Icc fun r _ => hDpt r
    _ = ENNReal.ofReal c * ((∫⁻ r in Icc s t, W [0] r) + ∫⁻ r in Icc s t, W [1] r) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hW0]
    _ ≤ ENNReal.ofReal c * ((∫⁻ r in Icc 0 t, W [0] r) + ∫⁻ r in Icc 0 t, W [1] r) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (lintegral_mono_set hsub₀) (lintegral_mono_set hsub₀)) zero_le
    _ ≤ ENNReal.ofReal c * curvNorm S B F 0 t 1 := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [curvNorm, Finset.sum_range_succ]
      refine le_trans ?_ le_add_self
      simp only [W, covariantDerivativeWords, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one]
      exact add_le_add le_add_self le_add_self
    _ ≤ _ := mul_le_mul_of_nonneg_left (curvNorm_mono_interval S B F le_rfl ht 1) zero_le
  have hreal {y : ℝ} (hy : ENNReal.ofReal y ≤ ENNReal.ofReal c * X) : y ≤ c * X.toReal := by
    have hfin : ENNReal.ofReal c * X ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX
    have h := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hy
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h
  change ENNReal.ofReal (Real.sqrt (1 + (A + D ^ 2))) ≤ _
  calc
    _ ≤ ENNReal.ofReal (1 + Real.sqrt A + D) := by
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      nlinarith [Real.sq_sqrt hA₀, Real.sqrt_nonneg A, mul_nonneg (Real.sqrt_nonneg A) hD₀]
    _ ≤ ENNReal.ofReal (C * (1 + X.toReal)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 1 + c * X.toReal + c * X.toReal :=
          add_le_add (add_le_add_right (hreal hA) _) (hreal hD)
        _ ≤ _ := by dsimp only [C]; nlinarith [ENNReal.toReal_nonneg (a := X)]
    _ = _ := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg,
        ENNReal.ofReal_one, ENNReal.ofReal_toReal hX]

end SchauderSourceControl

end YangMillsGlobal

end
