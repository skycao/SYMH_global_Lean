/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Stochastic.JumpKernel
public import YangMillsGlobal.Stochastic.JumpFluctuationMoments
public import YangMillsGlobal.Frozen.SYMHEps.CovCodiff

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.Stochastic.ShiftedLinearField
import YangMillsGlobal.Stochastic.ClosedSourceCurvatureBounds

/-! # The curl and divergence of the glued jump kernel

Internal helpers for #107, `Yang-Mills_Global.tex` §10 (L12473–12485, L12562–12620).
-/

public section

namespace YangMillsGlobal

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace

section JumpCurlDivKernel

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem jumpSlice_closed_source (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun r => Bp (σ + r)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
      Kp t (torusProj p.1) (torusProj p.2)) ∧
      ∀ x z w, Kp t x z (rotBlock LinearMap.id w) = rotBlock LinearMap.id (Kp t x z w) := by
  have hShift : IsYMFlowOn S (Icc 0 (a + 2 - σ)) (fun r => Bp (σ + r)) :=
    (hBp.comp_const_add σ).mono fun r hr =>
      show σ + r ∈ Icc σ (a + 2) from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let b := (t - σ) / 2
  have hb : 0 < b := half_pos (sub_pos.mpr ht.1)
  obtain ⟨K, hK, hKq, _, hrot, _⟩ := exists_curvatureKernel_closed_source_joint_bracket.{_, _, 0} S
    hb (half_lt_self (sub_pos.mpr ht.1)) (sub_le_sub_right ht.2 σ) hShift hqp
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hEq (x z : Torus2) : Kp t x z = K 0 z x := by
    have hcont := continuousOn_closedSourceSlice_apply (K := fun r y => K r y x)
      (continuousOn_closedSourceJointSlice hK.continuousOn x) z 0 h0
    have hmem : Ioc 0 b ∈ 𝓝[>] (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hb)] with r hr hbr
      exact ⟨hr, hbr.le⟩
    have hlim := hcont.tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
        (Filter.mem_of_superset hmem Ioc_subset_Icc_self)))
    apply tendsto_nhds_unique_of_eventuallyEq (hKp t ht x z) hlim
    filter_upwards [hmem] with r hr
    exact (hKq r hr z x).symm
  refine ⟨?_, fun x z w => ?_⟩
  · simp_rw [hEq]
    exact hK.comp_contDiff (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))
      (fun _ => ⟨h0, mem_univ _⟩)
  · rw [hEq]
    exact hrot 0 h0 z x w

/-- Internal (L12471–12472 with the jump, L12580–12594; the source slice commutes with the fibre
rotation `R = rotBlock id`). For `t ∈ (σ, a + 2]`, `Kp t x z (R w) = R (Kp t x z w)`. Route:
`isCovHeatKernelCurv_rotBlock_comm` for `Bp(σ + ·)` on `Ioc 0 (a + 2 − σ)` (`0 < a + 2 − σ` from
`ht`; flow by `IsYMFlowOn.comp_const_add` and `IsYMFlowOn.mono`) at every source `r ∈ (0, t − σ)`;
both sides of the identity at `r` converge as `r ↓ 0` (evaluation at `R w` and post-composition
with the continuous `R` are continuous), so the limits agree by `tendsto_nhds_unique` in the
`NeBot` filter `𝓝[>] 0` (the identity is a closed condition). After merging `origin/main` (#293)
a 10-line corollary instead: `closedSourceJointCurvatureKernel_rotBlock_comm` (or the 4th conjunct
of `exists_curvatureKernel_closed_source_joint_bracket`, `Stochastic/ClosedSourceCurvatureBounds`)
at `r = 0`, identified with `Kp t x z` by `tendsto_nhds_unique`. -/
theorem jumpSlice_rotBlock_comm (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) (x z : Torus2) (w : OneFormVal 𝔤) :
    Kp t x z (rotBlock LinearMap.id w) = rotBlock LinearMap.id (Kp t x z w) := by
  exact (jumpSlice_closed_source S hBp hqp hKp ht).2 x z w

/-- Internal (L12471–12472 with the jump; the lead on #107: "fibre rotation commutes with the
glued kernel by commuting through the two factors and the torus integral"). For `a < s < σ < t ≤
a + 2`, `Q(s, y; t, x) R = R Q(s, y; t, x)`. Route: `hQ`, then
`integral_clm_comp_rotBlock_id_comm` (`Stochastic/JumpKernel`) with the outgoing factor
`jumpSlice_rotBlock_comm` and the incoming factor `isCovHeatKernelCurv_rotBlock_comm` for
`Bm(a + ·)` on `Ioc 0 (σ − a)` (source `s − a > 0`, target `σ − a`), which is all `hBm` is used
for; rev3: `hBm` on `Ioc a σ` (that lemma already takes `IsYMFlowOn S (Ioc 0 T) B`). -/
theorem jumpKernel_rotBlock_comm (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) (y x : Torus2)
    (w : OneFormVal 𝔤) :
    Q s y t x (rotBlock LinearMap.id w) = rotBlock LinearMap.id (Q s y t x w) := by
  have hShift : IsYMFlowOn S (Ioc 0 (σ - a)) (fun r => Bm (a + r)) :=
    (hBm.comp_const_add a).mono fun r hr =>
      show a + r ∈ Ioc a σ from ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [hQ s hs y t ht x]
  exact integral_clm_comp_rotBlock_id_comm (Kp t x) (qm (s - a) y (σ - a))
    (fun z => jumpSlice_rotBlock_comm S hBp hqp hKp ht x z)
    (fun z v => isCovHeatKernelCurv_rotBlock_comm S (sub_pos.mpr (hs.1.trans hs.2))
      hShift hqm (sub_pos.mpr hs.1) (sub_lt_sub_right hs.2 a) le_rfl y z v) w

/-- Internal (L12473–12478 with the jump, column form; the lead's "closed outgoing column
identity"). For `a < s < σ < t ≤ a + 2`, any connection `A` and `x`:
`curl_A(Q(s, y; t, ·) v)(x) = −∇_A^*(Q(s, y; t, ·) (R v))(x)`. Route:
`covariantCurl_eq_neg_covCodiff_rotBlock_id_of_comm` (`Stochastic/JumpKernel`) with
`K = Q s y t` and `jumpKernel_rotBlock_comm`; equivalently, after `funext` with `hQ`,
`covariantCurl_integral_clm_comp_eq_neg_covCodiff_rotBlock_id` with the two factor commutations.
No regularity is used; rev3: `hBm` on `Ioc a σ`, only forwarded to `jumpKernel_rotBlock_comm`. -/
theorem covariantCurl_jumpKernel_eq_neg_covCodiff_rotBlock (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) (y : Torus2)
    (A : Torus2 → OneFormVal 𝔤) (v : OneFormVal 𝔤) (x : Torus2) :
    covariantCurl S A (fun x' => Q s y t x' v) x =
      -covCodiff S.bracket A (fun x' => Q s y t x' (rotBlock LinearMap.id v)) x := by
  exact covariantCurl_eq_neg_covCodiff_rotBlock_id_of_comm S (Q s y t)
    (jumpKernel_rotBlock_comm S hBm hBp hqm hqp hKp hQ hs ht y) A v x

private theorem covDTerminalKernel_component (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) {Q : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ContDiff ℝ 1 (Q ∘ torusProj)) (k i : Fin 2) (x : Torus2) (v : OneFormVal 𝔤) :
    covDTerminalKernel (oneFormKernelConnection S.bracket A k) k Q x v i =
      covD S.bracket A k (fun z => Q z v i) x := by
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).comp
    (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) v)
  have hconnection :
      oneFormKernelConnection S.bracket A k x (Q x v) i = S.bracket (A x k) (Q x v i) := by
    classical
    change ∑ j : Fin 2, S.bracket (if j = i then A x k else 0) (Q x v j) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji]
    · simp
  have hpartial : torusPartial k (fun z => Q z v i) x = L (torusPartial k Q x) := by
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hD := hQ.differentiable (by simp) ξ
    have h := L.hasFDerivAt.comp ξ hD.hasFDerivAt
    change HasFDerivAt ((fun z => Q z v i) ∘ torusProj) _ ξ at h
    rw [torusPartial_torusProj h.differentiableAt, h.fderiv, torusPartial_torusProj hD]
    rfl
  unfold covDTerminalKernel covD
  simp only [add_apply, ContinuousLinearMap.comp_apply, PiLp.add_apply]
  exact congrArg₂ (· + ·) hpartial.symm hconnection

private theorem exists_curlDiv_gradient_combinations :
    ∃ L₀ L₁ : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
      (∀ u v, (L₀ u + L₁ v) 0 = u 1 - v 0 ∧ (L₀ u + L₁ v) 1 = u 0 + v 1) ∧
      ∀ u, ‖L₀ u‖ = ‖u‖ ∧ ‖L₁ u‖ = ‖u‖ := by
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let pack (F G : OneFormVal 𝔤 →L[ℝ] 𝔤) : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 2 → 𝔤)).symm.toLinearMap.comp
      (LinearMap.pi ![F.toLinearMap, G.toLinearMap])).toContinuousLinearMap
  refine ⟨pack (P 1) (P 0), pack (-P 0) (P 1), fun u v => ⟨?_, rfl⟩, fun u => ⟨?_, ?_⟩⟩
  · exact (sub_eq_add_neg _ _).symm
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    exact add_comm _ _
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    change ‖-u 0‖ ^ 2 + ‖u 1‖ ^ 2 = _
    rw [norm_neg]

private theorem exists_curlDiv_column_map (S : YMHSetting n 𝔤 V)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2)
    {Q : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} (hQ : ContDiff ℝ 1 (Q ∘ torusProj)) :
    ∃ K : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤, ∀ v,
      K v 0 = covariantCurl S A (fun z => Q z v) x ∧
      K v 1 = -covCodiff S.bracket A (fun z => Q z v) x := by
  obtain ⟨L₀, L₁, hL, _⟩ := exists_curlDiv_gradient_combinations (𝔤 := 𝔤)
  let D (k : Fin 2) := covDTerminalKernel (oneFormKernelConnection S.bracket A k) k Q x
  refine ⟨L₀.comp (D 0) + L₁.comp (D 1), fun v => ?_⟩
  simpa only [D, add_apply, ContinuousLinearMap.comp_apply, covDTerminalKernel_component S A hQ,
    covariantCurl, covCodiff, Fin.sum_univ_two, neg_neg] using hL (D 0 v) (D 1 v)

/-- Internal (L12473–12478 with the jump, the trace form of `E|curl|² = E|div|²`). For
`a < s < σ < t ≤ a + 2`, any `A`, `x` and orthonormal basis `e` of `𝔤²`,
`Σ_i |curl_A(Q(s, y; t, ·) e_i)(x)|² = Σ_i |∇_A^*(Q(s, y; t, ·) e_i)(x)|²`. Route: as
`sum_norm_sq_covariantCurl_isCovHeatKernelCurv_eq`, with `contDiff_jumpKernel_target` for the
linearity of `v ↦ ∇_A^*(Q(s, y; t, ·) v)(x)`, `covariantCurl_jumpKernel_eq_neg_covCodiff_rotBlock`
and `sum_norm_sq_apply_rotBlock_id_eq`. Rev3: `hBm` on `Ioc a σ`. -/
theorem sum_norm_sq_covariantCurl_jumpKernel_eq (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {s t : ℝ} (hs : s ∈ Ioo a σ) (ht : t ∈ Ioc σ (a + 2)) (y : Torus2)
    (A : Torus2 → OneFormVal 𝔤) (x : Torus2) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
    ∑ i, ‖covariantCurl S A (fun x' => Q s y t x' (e i)) x‖ ^ 2 =
      ∑ i, ‖covCodiff S.bracket A (fun x' => Q s y t x' (e i)) x‖ ^ 2 := by
  obtain ⟨K, hK⟩ := exists_curlDiv_column_map S A x
    ((contDiff_jumpKernel_target S hBp hqm hqp hKp hQ hs ht y).of_le (by simp))
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 1).comp K
  have hL (v : OneFormVal 𝔤) :
      L v = -covCodiff S.bracket A (fun z => Q s y t z v) x := (hK v).2
  simp_rw [covariantCurl_jumpKernel_eq_neg_covCodiff_rotBlock S hBm hBp hqm hqp hKp hQ hs ht
    y A _ x, ← hL]
  simpa only [ContinuousLinearMap.coe_coe, hL, norm_neg] using
    sum_norm_sq_apply_rotBlock_id_eq L.toLinearMap e

/-- Internal (L12438, L12484 with the jump; the curl/div kernel exists, so `hK` below is not
vacuous). For `t ∈ (σ, a + 2]`, any `A` and `x` there is `K` with
`K(s, y) v = (curl_A(Q(s, y; t, ·) v)(x), −∇_A^*(Q(s, y; t, ·) v)(x))` for `a < s < σ`. Route: as
`exists_curlDivKernel_isCovHeatKernelCurv_shift` (copy of the private
`exists_shiftedCurlDiv_coefficients`), with the differentiability of the column from
`contDiff_jumpKernel_target`; `K` is that map on `(a, σ)` and `0` elsewhere. No `hBm` (as C3). -/
theorem exists_curlDivKernel_jumpKernel (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) (A : Torus2 → OneFormVal 𝔤) (x : Torus2) :
    ∃ K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤, ∀ s ∈ Ioo a σ, ∀ y v,
      K s y v 0 = covariantCurl S A (fun x' => Q s y t x' v) x ∧
      K s y v 1 = -covCodiff S.bracket A (fun x' => Q s y t x' v) x := by
  classical
  have hex (s : ℝ) (y : Torus2) (hs : s ∈ Ioo a σ) := exists_curlDiv_column_map S A x
    ((contDiff_jumpKernel_target S hBp hqm hqp hKp hQ hs ht y).of_le (by simp))
  refine ⟨fun s y => if hs : s ∈ Ioo a σ then (hex s y hs).choose else 0, ?_⟩
  intro s hs y v
  simpa only [dite_eq_left hs] using (hex s y hs).choose_spec v

/-- Internal (L12471–12479 and Q5f with the jump; the curl/div kernel in terms of the terminal
gradients). With `A = B(t) = Bp t`, for `a < s < σ`:
`K(s, y) v = (∇⁰Q v)₁ − (∇¹Q v)₀` in component `0` and `(∇⁰Q v)₀ + (∇¹Q v)₁` in component `1`,
`∇^k Q = curvatureTerminalGradientKernel S Bp Q k s y t x`. Route: as
`curlDivKernel_shift_eq_terminalGradientKernel` (unfold `covariantCurl`, `covCodiff`, `covD`,
`covDTerminalKernel`, diagonal `oneFormKernelConnection`, `Proofs.covDTerminalKernel_apply` with
the `C¹` column from `contDiff_jumpKernel_target`). No `hBm` (as C3). -/
theorem curlDivKernel_jump_eq_terminalGradientKernel (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a σ, ∀ y v,
      K s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x) :
    ∀ s ∈ Ioo a σ, ∀ y v,
      K s y v 0 = (curvatureTerminalGradientKernel S Bp Q 0 s y t x v) 1 -
          (curvatureTerminalGradientKernel S Bp Q 1 s y t x v) 0 ∧
        K s y v 1 = (curvatureTerminalGradientKernel S Bp Q 0 s y t x v) 0 +
          (curvatureTerminalGradientKernel S Bp Q 1 s y t x v) 1 := by
  intro s hs y v
  have hSmooth : ContDiff ℝ 1 (Q s y t ∘ torusProj) :=
    (contDiff_jumpKernel_target S hBp hqm hqp hKp hQ hs ht y).of_le (by simp)
  simpa only [curvatureTerminalGradientKernel, covDTerminalKernel_component S (Bp t) hSmooth,
    covariantCurl, covCodiff, Fin.sum_univ_two, neg_neg] using hK s hs y v

/-- Internal (L12481–12484 with the jump, route (b); the curl/div kernel is admissible for the
window lemmas). `(s, y) ↦ K(s, y)` is smooth on `(a, σ) × 𝕋²`. Route:
`curlDivKernel_jump_eq_terminalGradientKernel` (`K = Λ ∘ (∇⁰Q, ∇¹Q)` on the open set, a fixed
continuous linear `Λ`), DraftJ's `contDiffOn_terminalGradient_jumpKernel_source` for `k = 0, 1`,
`ContDiffOn.congr`. No `hBm`: the cited lemma has none. -/
theorem contDiffOn_curlDivKernel_jump_source (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a σ, ∀ y v,
      K s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ) := by
  obtain ⟨L₀, L₁, hL, _⟩ := exists_curlDiv_gradient_combinations (𝔤 := 𝔤)
  let G (k : Fin 2) (z : ℝ × (Fin 2 → ℝ)) :=
    curvatureTerminalGradientKernel S Bp Q k z.1 (torusProj z.2) t x
  have hG (k : Fin 2) : ContDiffOn ℝ (⊤ : ℕ∞) (G k) (Ioo a σ ×ˢ univ) :=
    contDiffOn_terminalGradient_jumpKernel_source S hBp hqm hqp hKp hQ k ht x
  refine ((contDiffOn_const (c := L₀)).clm_comp (hG 0) |>.add
    ((contDiffOn_const (c := L₁)).clm_comp (hG 1))).congr ?_
  intro z hz
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  have h := curlDivKernel_jump_eq_terminalGradientKernel S hBp hqm hqp hKp hQ ht x hK
    z.1 hz.1 (torusProj z.2) v
  exact Fin.forall_fin_two.mpr ⟨h.1.trans (hL (G 0 z v) (G 1 z v)).1.symm,
    h.2.trans (hL (G 0 z v) (G 1 z v)).2.symm⟩

private theorem exists_heatKernel_bound_on_compact_lags {a b : ℝ} (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ d ∈ Icc a b, ∀ z : Torus2, torusHeatKernel d z ≤ D := by
  have hc : Continuous (fun p : Icc a b × Torus2 => torusHeatKernel p.1 p.2) := by
    apply (IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap).continuous_comp_iff.mp
    exact contDiffOn_torusHeatKernel_lift.continuousOn.comp_continuous
      (continuous_subtype_val.prodMap continuous_id) (fun p =>
        ⟨ha.trans_le p.1.property.1, mem_univ _⟩)
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), fun d hd z =>
    (le_abs_self _).trans ((hM (⟨d, hd⟩, z) (mem_univ _)).trans (le_max_right _ _))⟩

/-- Internal (L12435–12441 with the jump, uniform in `x`; the curl/div kernel is bounded on the
noise window). There is `C` such that every curl/div kernel `K` at every field point `x` has
`‖K(s, y)‖ ≤ C` for `a < s < σ`. Rev3 (plan D4): `Bm` on `Ioc a σ`, plus `hInt`, which is exactly
what makes the bound uniform as `s ↓ a`. Route: `curlDivKernel_jump_eq_terminalGradientKernel`
(`‖K(s, y)‖ ≤ 2 max_k ‖∇^k Q‖`), `exists_norm_terminalGradient_jumpKernel_le_of_Ioc` (J2b) at
`m = (σ + t)/2` (lag `8(t − m) + (m − s) ≥ 4(t − σ) > 0`), `∫_s^σ ≤ ∫_a^σ` by
`intervalIntegral.integral_mono_interval` with `hInt` (nonnegative integrand), and a uniform
bound of `p(τ, ·)` for `τ ≥ 4(t − σ)` (re-prove the private
`exists_torusHeatKernel_bound_of_pos_lag` of `Stochastic/ShiftedFieldKernels`). If plan row J3
has already made the `Ioc` window bound of `JumpFluctuationMoments` public, cite it instead. -/
theorem exists_norm_curlDivKernel_jump_le_uniform (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Torus2) {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
      (∀ s ∈ Ioo a σ, ∀ y v,
        K s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
        K s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x) →
      ∀ s ∈ Ioo a σ, ∀ y, ‖K s y‖ ≤ C := by
  by_cases haσ : a < σ
  swap
  · exact ⟨1, zero_lt_one, fun _ _ _ _ hs => (haσ (hs.1.trans hs.2)).elim⟩
  let m := (σ + t) / 2
  have hσm : σ < m := by dsimp [m]; linarith [ht.1]
  have hmt : m < t := by dsimp [m]; linarith [ht.1]
  have hlag : t - m ≤ 1 := by dsimp [m]; linarith [ht.2]
  obtain ⟨C, hC, hgrad⟩ := exists_norm_terminalGradient_jumpKernel_le_of_Ioc
    (n := n) (𝔤 := 𝔤) (V := V)
  obtain ⟨D, hD, hheat⟩ := exists_heatKernel_bound_on_compact_lags
    (a := 8 * (t - m)) (b := 8 * (t - m) + (m - a)) (by positivity)
  let F (B : ℝ → Torus2 → OneFormVal 𝔤) (r : ℝ) :=
    ⨆ z : Torus2, ‖curvature S (B r) z 0 1‖
  let A := 4 * ‖S.bracket.toContinuousBilinearMap‖
  let W := weightedCurvatureGradient01L1 S S.bracket Bp m t
  have hW : 0 ≤ W := by
    apply intervalIntegral.integral_nonneg hmt.le
    intro r _
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity)
      (Real.iSup_nonneg fun _ => norm_nonneg _))
  let E := C * Real.exp (A * ((∫ r in a..σ, F Bm r) + ∫ r in σ..t, F Bp r)) *
    (1 + W) / Real.sqrt (t - m) * D
  have hE : 0 < E := by dsimp [E]; positivity
  have hbound {s : ℝ} (hs : s ∈ Ioo a σ) (k : Fin 2) (y x : Torus2) :
      ‖curvatureTerminalGradientKernel S Bp Q k s y t x‖ ≤ E := by
    have hmon : (∫ r in s..σ, F Bm r) ≤ ∫ r in a..σ, F Bm r :=
      intervalIntegral.integral_mono_interval hs.1.le hs.2.le le_rfl
        (Eventually.of_forall fun _ => Real.iSup_nonneg fun _ => norm_nonneg _) hInt
    have hexp : Real.exp (A * ((∫ r in s..σ, F Bm r) + ∫ r in σ..t, F Bp r)) ≤
        Real.exp (A * ((∫ r in a..σ, F Bm r) + ∫ r in σ..t, F Bp r)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add_left hmon _) (by positivity))
    refine (hgrad S hBm hBp hqm hqp hKp hQ hs.1 hs.2 hσm hmt ht.2 hlag k y x).trans ?_
    have hd : 8 * (t - m) + (m - s) ∈ Icc (8 * (t - m)) (8 * (t - m) + (m - a)) :=
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
    exact mul_le_mul
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hC.le) (by positivity))
        (Real.sqrt_nonneg _)) (hheat _ hd _) (torusHeatKernel_pos (by linarith [hd.1]) _).le
      (by positivity)
  obtain ⟨L₀, L₁, hL, hn⟩ := exists_curlDiv_gradient_combinations (𝔤 := 𝔤)
  refine ⟨E + E, add_pos hE hE, fun x K hK s hs y => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  let U (k : Fin 2) := curvatureTerminalGradientKernel S Bp Q k s y t x
  have heq : K s y v = L₀ (U 0 v) + L₁ (U 1 v) := by
    apply PiLp.ext
    have h := curlDivKernel_jump_eq_terminalGradientKernel S hBp hqm hqp hKp hQ ht x hK s hs y v
    exact Fin.forall_fin_two.mpr ⟨h.1.trans (hL (U 0 v) (U 1 v)).1.symm,
      h.2.trans (hL (U 0 v) (U 1 v)).2.symm⟩
  rw [heq, add_mul]
  exact (norm_add_le _ _).trans (by
    rw [(hn _).1, (hn _).2]
    exact add_le_add
      (((U 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hbound hs 0 y x) (norm_nonneg _)))
      (((U 1).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hbound hs 1 y x) (norm_nonneg _))))

/-- Internal (L13227–13261 and Q5f with the jump; continuity of the curl/div kernel family in the
field point). For a family `K_x` of curl/div kernels (`A = Bp t`), `x ↦ K_x(s, y)` is continuous
for `a < s < σ`. Route: `curlDivKernel_jump_eq_terminalGradientKernel` and the continuity of
`x ↦ ∇^k Q(s, y; t, x)` from `continuous_jumpKernel_field` (which takes no pre-jump flow
hypothesis; as `continuous_curlDivKernel_shift_target`). No `hBm` at all, so it applies to `Bm`
on `Ioc a σ`; binder order `{Bp} (hBp) {Bm}`. -/
theorem continuous_curlDivKernel_jump_target (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {Bm : ℝ → Torus2 → OneFormVal 𝔤}
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2))
    {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ x, ∀ s ∈ Ioo a σ, ∀ y v,
      K x s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K x s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x) :
    ∀ s ∈ Ioo a σ, ∀ y, Continuous fun x => K x s y := by
  intro s hs y
  obtain ⟨L₀, L₁, hL, _⟩ := exists_curlDiv_gradient_combinations (𝔤 := 𝔤)
  let G (k : Fin 2) (x : Torus2) := curvatureTerminalGradientKernel S Bp Q k s y t x
  have hG (k : Fin 2) : Continuous (G k) :=
    ((continuous_jumpKernel_field S hBp hqm hqp hKp hQ hs ht).2 k).comp
      (continuous_const.prodMk continuous_id)
  refine ((continuous_const (y := L₀)).clm_comp (hG 0) |>.add
    ((continuous_const (y := L₁)).clm_comp (hG 1))).congr ?_
  intro x
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  have h := curlDivKernel_jump_eq_terminalGradientKernel S hBp hqm hqp hKp hQ ht x (hK x) s hs y v
  exact Fin.forall_fin_two.mpr ⟨(hL (G 0 x v) (G 1 x v)).1.trans h.1.symm,
    (hL (G 0 x v) (G 1 x v)).2.trans h.2.symm⟩

/-- Internal (L12484–12485 with the jump; `∫∫ K h = (curl_{B(t)} u_h, −∇^*_{B(t)} u_h)(t, x)`). For
`h` in the smooth test class (C^∞ lift, time support `[c, d] ⊆ (a, σ)`) the slab integral of `K h`
is integrable and its components are the curl and minus the codifferential at `x` of
`u_h(t, ·) = ∫_a^σ ∫ Q(s, y; t, ·) h(s, y)`. Route: as
`integral_curlDivKernel_shift_eq_covariantCurl_duhamel`: on `[c, d] × 𝕋² × 𝕋²` the map
`(s, y, x') ↦ Q(s, y; t, x')` is `C¹` in `x'` with `∂_{x'}Q` bounded
(`curlDivKernel_jump_eq_terminalGradientKernel`,
`exists_norm_terminalGradient_jumpKernel_le_of_Ioc`; the exponent `∫_s^σ ≤ ∫_c^σ` is finite on
`[c, d]` without `hInt`)
and jointly continuous (`contDiffOn_jumpKernel_source`, `continuous_jumpKernel_field`), so
`∂_{x'}` passes under `∫∫` (dominated differentiation), then Fubini on `vol_ℝ ⊗ vol_𝕋²`. If
`c > d`, `h = 0` and both sides vanish.
The pre-jump flow hypothesis of the draft was unused and has been removed. -/
theorem integral_curlDivKernel_jump_eq_covariantCurl_duhamel (S : YMHSetting n 𝔤 V) {a σ : ℝ}
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (ht : t ∈ Ioc σ (a + 2)) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a σ, ∀ y v,
      K s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x)
    {h : ℝ × Torus2 → OneFormVal 𝔤}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => h (p.1, torusProj p.2)))
    {c d : ℝ} (hac : a < c) (hdσ : d < σ)
    (hsupp : ∀ z : ℝ × Torus2, z.1 ∉ Icc c d → h z = 0) :
    Integrable (fun z : ℝ × Torus2 => K z.1 z.2 (h z))
        ((volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioo a σ)) ∧
      (∫ z in Prod.fst ⁻¹' Ioo a σ, K z.1 z.2 (h z) 0) =
        covariantCurl S (Bp t) (fun x' => ∫ s in a..σ, ∫ y, Q s y t x' (h (s, y))) x ∧
      (∫ z in Prod.fst ⁻¹' Ioo a σ, K z.1 z.2 (h z) 1) =
        -covCodiff S.bracket (Bp t)
          (fun x' => ∫ s in a..σ, ∫ y, Q s y t x' (h (s, y))) x := by
  -- The incoming kernel predicate already gives smoothness on the forcing support.
  by_cases hcd : c ≤ d
  swap
  · have hzero (z : ℝ × Torus2) : h z = 0 :=
      hsupp z fun hz => hcd (hz.1.trans hz.2)
    simp [hzero, covariantCurl, covCodiff, covD, torusPartial]
  have haσ : a < σ := hac.trans (hcd.trans_lt hdσ)
  let C := Icc c d ×ˢ (univ : Set Torus2)
  let slab : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  let μ := (volume : Measure (ℝ × Torus2)).restrict C
  have hC : IsCompact C := isCompact_Icc.prod isCompact_univ
  have hslab : MeasurableSet slab := measurableSet_Ioo.preimage measurable_fst
  have hCslab : C ⊆ slab := fun _ hz => ⟨hac.trans_le hz.1.1, hz.1.2.trans_lt hdσ⟩
  let F (w : Torus2) (z : ℝ × Torus2) := Q z.1 z.2 t w (h z)
  let lift (p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) :=
    F (torusProj p.1) (p.2.1, torusProj p.2.2)
  -- Smoothness of the two lifted factors gives joint smoothness on the support.
  let U := (univ : Set (Fin 2 → ℝ)) ×ˢ Ioo a σ ×ˢ (univ : Set (Fin 2 → ℝ))
  have hU : IsOpen U := isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)
  let X := ((Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ)) × OneFormVal 𝔤
  let U' : Set X := U ×ˢ univ
  have hA : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : X × (Fin 2 → ℝ) => Kp t (torusProj p.1.1.1) (torusProj p.2))
      (U' ×ˢ univ) :=
    ((jumpSlice_closed_source S hBp hqp hKp ht).1.comp
      (((contDiff_fst.comp contDiff_fst).comp contDiff_fst).prodMk contDiff_snd)).contDiffOn
  have hB : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) =>
      qm (p.1.1.2.1 - a) (torusProj p.1.1.2.2) (σ - a) (torusProj p.2)) (U' ×ˢ univ) := by
    have hSrc : ContDiff ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) =>
        (p.1.1.2.1 - a, p.1.1.2.2, σ - a, p.2)) := by
      have hp : ContDiff ℝ (⊤ : ℕ∞) (fun p : X × (Fin 2 → ℝ) => p.1.1.2) :=
        contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
      exact ((contDiff_fst.comp hp).sub contDiff_const).prodMk
        ((contDiff_snd.comp hp).prodMk (contDiff_const.prodMk contDiff_snd))
    exact hqm.1.comp hSrc.contDiffOn fun p hp =>
      ⟨sub_pos.mpr hp.1.1.2.1.1, sub_lt_sub_right hp.1.1.2.1.2 a, le_rfl⟩
  have hQjoint : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) =>
        Q p.2.1 (torusProj p.2.2) t (torusProj p.1)) U := by
    have hcomp := contDiffOn_torusIntegral_comp_of_lift (U := U')
      (A := fun p z => Kp t (torusProj p.1.1) z)
      (B := fun p z => qm (p.1.2.1 - a) (torusProj p.1.2.2) (σ - a) z)
      (hU.prod isOpen_univ) hA hB
    refine (hcomp.comp (contDiff_id.prodMk (contDiff_const (c := (0 : OneFormVal 𝔤)))).contDiffOn
      (fun p hp => show (p, (0 : OneFormVal 𝔤)) ∈ U' from ⟨hp, mem_univ _⟩)).congr ?_
    intro p hp
    exact hQ p.2.1 hp.2.1 (torusProj p.2.2) t ht (torusProj p.1)
  have hOn : ContDiffOn ℝ 1 lift U :=
    (hQjoint.of_le (by simp)).clm_apply
      (((hh.of_le (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).comp contDiff_snd).contDiffOn)
  have hLift : ContDiff ℝ 1 lift := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U
    · exact hOn.contDiffAt (hU.mem_nhds hp)
    · have hnot : p.2.1 ∉ Icc c d :=
        fun h => hp ⟨mem_univ _, ⟨hac.trans_le h.1, h.2.trans_lt hdσ⟩, mem_univ _⟩
      have hnear : ∀ᶠ v in 𝓝 p, v.2.1 ∉ Icc c d :=
        (isClosed_Icc.isOpen_compl.preimage (continuous_fst.comp continuous_snd)).mem_nhds hnot
      apply (contDiffAt_const (c := (0 : OneFormVal 𝔤))).congr_of_eventuallyEq
      filter_upwards [hnear] with v hv
      exact show lift v = 0 by simp [lift, F, hsupp (v.2.1, torusProj v.2.2) hv]
  -- Retain the two spatial covariant derivatives through the supported Bochner integral.
  let : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let D (ξ : Fin 2 → ℝ) (z : ℝ × Torus2) :=
    fderiv ℝ (fun η => F (torusProj η) z) ξ
  have hDeriv (ξ : Fin 2 → ℝ) (r : ℝ) (η : Fin 2 → ℝ) :
      HasFDerivAt (fun v => F (torusProj v) (r, torusProj η))
        ((fderiv ℝ lift (ξ, (r, η))).comp (ContinuousLinearMap.inl ℝ _ _)) ξ := by
    simpa only [lift, Function.comp_def] using
      ((hLift.differentiable (by simp) (ξ, (r, η))).hasFDerivAt.comp ξ
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) ξ (r, η)))
  have hDiff (ξ : Fin 2 → ℝ) (z : ℝ × Torus2) :
      HasFDerivAt (fun v => F (torusProj v) z) (D ξ z) ξ := by
    obtain ⟨r, y⟩ := z
    obtain ⟨η, rfl⟩ := torusProj_surjective y
    exact (hDeriv ξ r η).differentiableAt.hasFDerivAt
  have hQuot : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) torusProj) :=
    IsOpenQuotientMap.id.prodMap torusProj_isOpenQuotientMap
  have hFCont : Continuous (fun p : (Fin 2 → ℝ) × ℝ × Torus2 => F (torusProj p.1) p.2) :=
    (IsOpenQuotientMap.id.prodMap hQuot).continuous_comp_iff.mp hLift.continuous
  have hDCont : Continuous (Function.uncurry D) := by
    apply (IsOpenQuotientMap.id.prodMap hQuot).continuous_comp_iff.mp
    refine ((hLift.continuous_fderiv (by simp)).clm_comp_const
      (ContinuousLinearMap.inl ℝ (Fin 2 → ℝ) (ℝ × (Fin 2 → ℝ)))).congr ?_
    intro p
    exact (hDeriv p.1 p.2.1 p.2.2).fderiv.symm
  have hFInt (ξ : Fin 2 → ℝ) : Integrable (F (torusProj ξ)) μ :=
    (hFCont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hC
  have hDInt (ξ : Fin 2 → ℝ) : Integrable (D ξ) μ :=
    (hDCont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hC
  let u (w : Torus2) := ∫ z, F w z ∂μ
  obtain ⟨ξ, rfl⟩ := torusProj_surjective x
  have huDeriv : HasFDerivAt (u ∘ torusProj) (∫ z, D ξ z ∂μ) ξ := by
    obtain ⟨N, hN, hNξ⟩ := exists_compact_mem_nhds ξ
    obtain ⟨M, hM⟩ := (hN.prod hC).exists_bound_of_continuousOn hDCont.continuousOn
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun v => F (torusProj v)) (F' := D) (bound := fun _ => M)
      hNξ (Eventually.of_forall fun v => (hFInt v).aestronglyMeasurable) (hFInt ξ)
      (hDInt ξ).aestronglyMeasurable ?_ (integrableOn_const hC.measure_ne_top) ?_
    · filter_upwards [ae_restrict_mem hC.measurableSet] with z hz v hv
      exact hM (v, z) ⟨hv, hz⟩
    · exact Eventually.of_forall fun z v _ => hDiff v z
  have hu (w : Torus2) : u w = ∫ s in a..σ, ∫ y, F w (s, y) := by
    have hμ : μ = ((volume : Measure ℝ).restrict (Icc c d)).prod volume := by
      rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod]
    obtain ⟨v, rfl⟩ := torusProj_surjective w
    have hi := hFInt v
    rw [hμ] at hi
    dsimp only [u]
    rw [hμ, integral_prod _ hi, intervalIntegral.integral_of_le haσ.le]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc ?_ ?_).symm
    · exact fun r hr => ⟨hac.trans_le hr.1, hr.2.trans hdσ.le⟩
    · intro r hr
      exact integral_eq_zero_of_ae (Eventually.of_forall fun y => by simp [F, hsupp (r, y) hr.2])
  let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤)
  let J (j i : Fin 2) (z : ℝ × Torus2) :=
    P i (D ξ z (Pi.single j 1)) + S.bracket (Bp t (torusProj ξ) j) (P i (F (torusProj ξ) z))
  have hJ (j i : Fin 2) : Continuous (J j i) := by
    have hDξ : Continuous (D ξ) :=
      hDCont.comp ((continuous_const (y := ξ)).prodMk continuous_id)
    have hFξ : Continuous (F (torusProj ξ)) :=
      hFCont.comp ((continuous_const (y := ξ)).prodMk continuous_id)
    exact ((P i).continuous.comp (hDξ.clm_apply continuous_const)).add
      ((S.bracket (Bp t (torusProj ξ) j)).toContinuousLinearMap.continuous.comp
        ((P i).continuous.comp hFξ))
  have hJcol (j i : Fin 2) (z : ℝ × Torus2) :
      covD S.bracket (Bp t) j (fun w => F w z i) (torusProj ξ) = J j i z := by
    have hd := (P i).hasFDerivAt.comp ξ (hDiff ξ z)
    change HasFDerivAt ((fun w => F w z i) ∘ torusProj) _ ξ at hd
    rw [covD, torusPartial_torusProj hd.differentiableAt, hd.fderiv]
    rfl
  have hJint (j i : Fin 2) : Integrable (J j i) μ :=
    (hJ j i).continuousOn.integrableOn_compact hC
  have hJu (j i : Fin 2) :
      covD S.bracket (Bp t) j (fun w => u w i) (torusProj ξ) = ∫ z, J j i z ∂μ := by
    let L := (S.bracket (Bp t (torusProj ξ) j)).toContinuousLinearMap.comp (P i)
    let M := (P i).comp
      (ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) (Pi.single j 1 : Fin 2 → ℝ))
    have hd := (P i).hasFDerivAt.comp ξ huDeriv
    change HasFDerivAt ((fun w => u w i) ∘ torusProj) _ ξ at hd
    rw [covD, torusPartial_torusProj hd.differentiableAt, hd.fderiv]
    change M (∫ z, D ξ z ∂μ) + L (∫ z, F (torusProj ξ) z ∂μ) = _
    have hMi : Integrable (fun z => M (D ξ z)) μ :=
      M.integrable_comp (σ := RingHom.id ℝ) (hDInt ξ)
    rw [← M.integral_comp_comm (𝕜 := ℝ) (Fₗ := 𝔤) (hDInt ξ),
      ← L.integral_comp_comm (𝕜 := ℝ) (Fₗ := 𝔤) (hFInt ξ),
      ← integral_add hMi (L.integrable_comp (hFInt ξ))]
    rfl
  let k (z : ℝ × Torus2) := K z.1 z.2 (h z)
  have hparts (z : ℝ × Torus2) (hz : z ∈ C) :
      k z 0 = J 0 1 z - J 1 0 z ∧ k z 1 = J 0 0 z + J 1 1 z := by
    simpa only [k, F, covariantCurl, covCodiff, Fin.sum_univ_two, neg_neg,
      ← hJcol] using hK z.1 (hCslab hz) z.2 (h z)
  have hkzero (z : ℝ × Torus2) (hz : z ∉ C) : k z = 0 := by
    simp [k, hsupp z (fun hs => hz ⟨hs, mem_univ _⟩)]
  have hkInt : IntegrableOn k C volume := by
    have hpack : Continuous (fun z => blockPair (J 0 1 z - J 1 0 z) (J 0 0 z + J 1 1 z)) := by
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.continuous.comp
      apply continuous_pi
      exact Fin.forall_fin_two.mpr ⟨(hJ 0 1).sub (hJ 1 0), (hJ 0 0).add (hJ 1 1)⟩
    exact (hpack.continuousOn.congr fun z hz =>
      PiLp.ext (Fin.forall_fin_two.mpr (hparts z hz))).integrableOn_compact hC
  have hkRestrict (i : Fin 2) : (∫ z in slab, k z i) = ∫ z, k z i ∂μ := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hslab hCslab ?_
    intro z hz
    rw [hkzero z hz.2]
    rfl
  refine ⟨hkInt.of_forall_sdiff_eq_zero hslab (fun z hz => hkzero z hz.2), ?_, ?_⟩
  · change (∫ z in slab, k z 0) =
      covariantCurl S (Bp t) (fun w => ∫ s in a..σ, ∫ y, F w (s, y)) (torusProj ξ)
    simp_rw [← hu]
    rw [hkRestrict, covariantCurl, hJu, hJu, ← integral_sub (hJint 0 1) (hJint 1 0)]
    exact integral_congr_ae ((ae_restrict_mem hC.measurableSet).mono fun z hz => (hparts z hz).1)
  · change (∫ z in slab, k z 1) =
      -covCodiff S.bracket (Bp t) (fun w => ∫ s in a..σ, ∫ y, F w (s, y)) (torusProj ξ)
    simp_rw [← hu]
    rw [hkRestrict, covCodiff, neg_neg, Fin.sum_univ_two, hJu, hJu,
      ← integral_add (hJint 0 0) (hJint 1 1)]
    exact integral_congr_ae ((ae_restrict_mem hC.measurableSet).mono fun z hz => (hparts z hz).2)

end JumpCurlDivKernel

end YangMillsGlobal

namespace YangMillsGlobal

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

section JumpCurlDivMoments

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

private theorem curlDiv_window_component_second_moment
    {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} (hW : IsCylindricalWiener 𝓕 P W)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {a σ : ℝ}
    (ha : 0 ≤ a) (haσ : a < σ)
    (hSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => K z.1 (torusProj z.2))
      (Ioo a σ ×ˢ univ))
    {C : ℝ} (hC : ∀ s ∈ Ioo a σ, ∀ y, ‖K s y‖ ≤ C)
    {L : Ω → OneFormVal 𝔤} (hLm : AEStronglyMeasurable L P)
    (hL : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) K w.1 w.2 - L ω) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
    MemLp L 2 P ∧ ∀ i : Fin 2, (∫ ω, ‖L ω i‖ ^ 2 ∂P) =
      ∫ z in Prod.fst ⁻¹' Ioo a σ, ∑ j, ‖K z.1 z.2 (e j) i‖ ^ 2 := by
  obtain ⟨F, hF, hlim⟩ := hW.exists_tendsto_eLpNorm_noisePathIntegral_window ha haσ hSmooth hC
  have hRep : L =ᵐ[P] hW.cylindricalVectorIntegral F :=
    tendstoInMeasure_ae_unique
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hL)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim)
  have hrestrict : (volume : Measure (ℝ × Torus2)).restrict (Prod.fst ⁻¹' Ioc a σ) =
      volume.restrict (Prod.fst ⁻¹' Ioo a σ) := by
    have hnull : ∀ᵐ z : ℝ × Torus2 ∂volume, z.1 ≠ σ := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume σ)
    apply Measure.restrict_congr_set
    filter_upwards [hnull] with z hz
    change (z.1 ∈ Ioc a σ) = (z.1 ∈ Ioo a σ)
    simp only [mem_Ioc, mem_Ioo, le_iff_lt_or_eq, hz, or_false]
  have hMem : MemLp L 2 P :=
    (hW.memLp_cylindricalVectorIntegral F).congr_norm hLm (hRep.symm.fun_comp norm)
  refine ⟨hMem, fun i => ?_⟩
  let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  rw [← hrestrict]
  exact (integral_congr_ae (hRep.fun_comp (fun v => ‖π v‖ ^ 2))).trans
    (hW.integral_sq_norm_clm_kernelVectorIntegral K a σ F hF π e)

/-- Internal (L12471–12479 with the jump, `E|curl|² = E|div|²` at a point; L12569–12571 "define
`u_h` as in the proof of Lemma `smoothB`"). Let `K` be the curl/div kernel at `(t, x)` and `L` the
`L²` window limit of `∫_r^{σ'} K ξ`. Then `E|L₀|² = E|L₁|²`. Route: DraftJ's
`IsCylindricalWiener.exists_tendsto_eLpNorm_noisePathIntegral_window` (inputs
`contDiffOn_curlDivKernel_jump_source`, `exists_norm_curlDivKernel_jump_le_uniform`) gives rows
`F` with `L = hW.cylindricalVectorIntegral F` a.s. (uniqueness of `L²` limits along the `NeBot`
filter, `hLm`); `IsCylindricalWiener.integral_sq_norm_clm_kernelVectorIntegral` with
`Λ = PiLp.proj 0`, `PiLp.proj 1`; the two integrands agree on `(a, σ)` by `hK`, `norm_neg` and
`sum_norm_sq_covariantCurl_jumpKernel_eq` (the slice `s = σ` is null). -/
theorem IsCylindricalWiener.integral_sq_norm_curl_eq_div_jump_of_window
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a σ, ∀ y v,
      K s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x)
    {L : Ω → OneFormVal 𝔤} (hLm : AEStronglyMeasurable L P)
    (hL : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) K w.1 w.2 - L ω) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    (∫ ω, ‖L ω 0‖ ^ 2 ∂P) = ∫ ω, ‖L ω 1‖ ^ 2 ∂P := by
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨C, _, hbound⟩ :=
    exists_norm_curlDivKernel_jump_le_uniform S hBm hInt hBp hqm hqp hKp hQ ht'
  have hSmooth := contDiffOn_curlDivKernel_jump_source S hBp hqm hqp hKp hQ ht' x hK
  let e := stdOrthonormalBasis ℝ (OneFormVal 𝔤)
  obtain ⟨_, hmoment⟩ :=
    curlDiv_window_component_second_moment hW ha haσ hSmooth (hbound x hK) hLm hL e
  rw [hmoment 0, hmoment 1]
  apply setIntegral_congr_fun (measurableSet_Ioo.preimage measurable_fst)
  intro z (hz : z.1 ∈ Ioo a σ)
  simp_rw [(hK z.1 hz z.2 _).1, (hK z.1 hz z.2 _).2, norm_neg]
  exact sum_norm_sq_covariantCurl_jumpKernel_eq S hBm hBp hqm hqp hKp hQ hz ht' z.2 (Bp t) x e

/-- Internal (L12481–12483 with the jump, first equality of the duality display at a point). In
the setting of the previous lemma, `|L₀|²` is integrable and
`E|L₀|² = ∫∫_{(a,σ) × 𝕋²} Σ_i |curl_{B(t)}(Q(s, y; t, ·) e_i)(x)|²`. With
`integral_curlDivKernel_jump_eq_covariantCurl_duhamel`, `dense_contDiff_timeSupport_Lp_two` and
`integral_sum_norm_sq_le_finrank_mul_of_dense` this gives `E|L₀|² ≤ dim 𝔤 · M` for every
`M ≥ 0` dominating `|curl u_h(t, x)|²/‖h‖²` on the test class: the duality step of L12484, which the
source-facing lemma assembles (no conditional `hM` helper is drafted). Route: as the previous
lemma, `IsCylindricalWiener.integral_sq_norm_clm_kernelVectorIntegral` with `Λ = PiLp.proj 0`
(integrability: `memLp_cylindricalVectorIntegral`), then `hK` on `(a, σ)`. -/
theorem IsCylindricalWiener.integral_sq_norm_curl_jump_of_window
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2) (x : Torus2)
    {K : ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ s ∈ Ioo a σ, ∀ y v,
      K s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x)
    {L : Ω → OneFormVal 𝔤} (hLm : AEStronglyMeasurable L P)
    (hL : Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) K w.1 w.2 - L ω) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
    Integrable (fun ω => ‖L ω 0‖ ^ 2) P ∧
      (∫ ω, ‖L ω 0‖ ^ 2 ∂P) = ∫ z in Prod.fst ⁻¹' Ioo a σ,
        ∑ i, ‖covariantCurl S (Bp t) (fun x' => Q z.1 z.2 t x' (e i)) x‖ ^ 2 := by
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨C, _, hbound⟩ :=
    exists_norm_curlDivKernel_jump_le_uniform S hBm hInt hBp hqm hqp hKp hQ ht'
  have hSmooth := contDiffOn_curlDivKernel_jump_source S hBp hqm hqp hKp hQ ht' x hK
  obtain ⟨hMem, hmoment⟩ :=
    curlDiv_window_component_second_moment hW ha haσ hSmooth (hbound x hK) hLm hL e
  let π := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) 0
  refine ⟨(π.comp_memLp' hMem).norm.integrable_sq, (hmoment 0).trans ?_⟩
  apply setIntegral_congr_fun (measurableSet_Ioo.preimage measurable_fst)
  intro z (hz : z.1 ∈ Ioo a σ)
  simp_rw [(hK z.1 hz z.2 _).1]

/-- Internal (L13983–14029 with the jump, W5: the curl/div field of `Z(t) = e^{(t−σ)Δ^F_{B(σ+)}}
Ψ_B(σ)` has a jointly measurable version in the `L²` window mode). A family `K_x` exists by
`exists_curlDivKernel_jumpKernel` (choice in `x`); then DraftJ's
`IsCylindricalWiener.exists_stronglyMeasurable_windowField` with
`contDiffOn_curlDivKernel_jump_source`, `exists_norm_curlDivKernel_jump_le_uniform` and
`continuous_curlDivKernel_jump_target`. Equivalently, `U = Λ(U⁰, U¹)` for versions `U^k` of
DraftJ's `∇^k` fields (`curlDivKernel_jump_eq_terminalGradientKernel`, linearity of
`noisePathIntegral` in the kernel). Mode: at each `x`, `L²(P)` limit along
`(𝓝[>] a) ×ˢ (𝓝[<] σ)`. -/
theorem IsCylindricalWiener.exists_stronglyMeasurable_curlDiv_jumpField
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2)
    {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ x, ∀ s ∈ Ioo a σ, ∀ y v,
      K x s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K x s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x) :
    ∃ U : Torus2 × Ω → OneFormVal 𝔤, StronglyMeasurable U ∧ ∀ x,
      Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (K x) w.1 w.2 - U (x, ω)) 2 P)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0) := by
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨C, _, hbound⟩ :=
    exists_norm_curlDivKernel_jump_le_uniform S hBm hInt hBp hqm hqp hKp hQ ht'
  have hSmooth (x : Torus2) :=
    contDiffOn_curlDivKernel_jump_source S hBp hqm hqp hKp hQ ht' x (hK x)
  have hcont := continuous_curlDivKernel_jump_target S hBp hqm hqp hKp hQ ht' hK
  exact hW.exists_stronglyMeasurable_windowField ha haσ hSmooth
    (fun x => hbound x (hK x)) hcont

/-- Internal (L13983–14029 with the jump: `E‖curl_{B(t)} Z‖²_{L²} = E‖div_{B(t)} Z‖²_{L²}`, and
the integrated duality display, for every version, W5). Let `U` be any version of the curl/div
jump field. Then `∫_x |U(x)ᵢ|²` is integrable for `i = 0, 1`, the two expectations agree, and
`E ∫_x |U(x)₀|² = ∫_x ∫∫_{(a,σ) × 𝕋²} Σ_i |curl_{B(t)}(Q(s, y; t, ·) e_i)(x)|²`. Route: for a.e.
`x` the section `U(x, ·)` is a.e.-strongly measurable
(`MeasureTheory.AEStronglyMeasurable.prodMk_left`), so `IsCylindricalWiener.integral_sq_norm_curl_
eq_div_jump_of_window` and `…_curl_jump_of_window` apply there; Tonelli
(`lintegral_prod` on the nonnegative `‖U‖²`, finite by `exists_norm_curlDivKernel_jump_le_uniform`
and the finite slab) and `integral_integral_swap`. -/
theorem IsCylindricalWiener.integral_integral_sq_norm_curlDiv_jumpField_eq
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2)
    {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ x, ∀ s ∈ Ioo a σ, ∀ y v,
      K x s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K x s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x)
    {U : Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K x) w.1 w.2 - U (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (OneFormVal 𝔤)) :
    (∀ i : Fin 2, Integrable (fun ω => ∫ x, ‖U (x, ω) i‖ ^ 2) P) ∧
      (∫ ω, (∫ x, ‖U (x, ω) 0‖ ^ 2) ∂P) = ∫ ω, (∫ x, ‖U (x, ω) 1‖ ^ 2) ∂P ∧
      (∫ ω, (∫ x, ‖U (x, ω) 0‖ ^ 2) ∂P) = ∫ x, ∫ z in Prod.fst ⁻¹' Ioo a σ,
        ∑ i, ‖covariantCurl S (Bp t) (fun x' => Q z.1 z.2 t x' (e i)) x‖ ^ 2 := by
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨C, _, hbound⟩ :=
    exists_norm_curlDivKernel_jump_le_uniform S hBm hInt hBp hqm hqp hKp hQ ht'
  have hSmooth (x : Torus2) :=
    contDiffOn_curlDivKernel_jump_source S hBp hqm hqp hKp hQ ht' x (hK x)
  have hcont := continuous_curlDivKernel_jump_target S hBp hqm hqp hKp hQ ht' hK
  have hMem := hW.memLp_windowField ha haσ hSmooth (fun x => hbound x (hK x)) hcont hU hlim
  have hSquare (i : Fin 2) :
      Integrable (fun z : Torus2 × Ω => ‖U z i‖ ^ 2) ((volume : Measure Torus2).prod P) :=
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).comp_memLp' hMem).norm.integrable_sq)
  have hSwap (i : Fin 2) :
      (∫ ω, (∫ x, ‖U (x, ω) i‖ ^ 2) ∂P) = ∫ x, ∫ ω, ‖U (x, ω) i‖ ^ 2 ∂P :=
    (integral_integral_swap (hSquare i)).symm
  refine ⟨fun i => (hSquare i).integral_prod_right, ?_, ?_⟩
  · rw [hSwap 0, hSwap 1]
    apply integral_congr_ae
    filter_upwards [hU.prodMk_left] with x hx
    exact hW.integral_sq_norm_curl_eq_div_jump_of_window
      S ha haσ hBm hInt hBp hqm hqp hKp hQ hσt ht x (hK x) hx (hlim x)
  · rw [hSwap 0]
    apply integral_congr_ae
    filter_upwards [hU.prodMk_left] with x hx
    exact (hW.integral_sq_norm_curl_jump_of_window
      S ha haσ hBm hInt hBp hqm hqp hKp hQ hσt ht x (hK x) hx (hlim x) e).2

/-- Internal (Q5f, L15188 and L15288 with the jump: the centered squared curl and divergence, the
jump companion of `exists_eLpNorm_wick_integral_sq_norm_curlDiv_shiftField_le`; route (b), W5). Let
`U` be any version of the curl/div jump field. For `i ∈ {0, 1}`, `X = ∫_x |U(x)ᵢ|²` is integrable
and for `p ≥ 2`
`‖X − E X‖_{L^p} ≤ C p e^{8‖[·,·]‖ J} (1 + 𝓕_{[σ,t],1})² (σ − a)^{1/2} (t − σ)^{−1}`, `J` as in the
kernel lemma. Not the triangle inequality on DraftJ's `∇^k` bound (centered squares are not
positive). Route: DraftJ's `IsCylindricalWiener.eLpNorm_sub_integral_bilinear_windowField_le` with
`K₁ = K₂ = K_x`, `β_x(u, w) = ⟨uᵢ, wᵢ⟩` (`‖β_x‖ ≤ 1`), inputs
`contDiffOn_curlDivKernel_jump_source`,
`exists_norm_curlDivKernel_jump_le_uniform`, `continuous_curlDivKernel_jump_target`; then
`curlDivKernel_jump_eq_terminalGradientKernel` (`K_x v = Λᵢ(∇⁰Q v, ∇¹Q v)`, `‖Λᵢ‖ ≤ 2`) and
`exists_setIntegral_sum_sq_integral_inner_clm_terminalGradient_jumpKernel_le`.
Rev3: `Bm` on `Ioc a σ` with `hInt`, matching the frozen `centered_curl_square_fluctuations`
(`Frozen/Section10/CenteredCurlSquareFluctuations`): with `i = 0`, `B = Bp`, `hInt` from T1 and
`qp`, `Kp`, `hQ` from J1b and J1a, the anchor's hypotheses are E5's (its curl component
`covD 0 (·1) − covD 1 (·0)` is `covariantCurl` by `rfl`); checked in `rev3/ProbeCentered3.lean`.
The anchor's right side then follows by T2 (`c = 8‖[·,·]‖ ≤ 2C₀`), plan row T3 for `𝓕` and
`Real.sqrt = rpow (1/2)`; its first conclusion (`∀ᵐ ω`, integrability in `x`) is plan row W2.
Explicit stand-ins (`exp`, `weightedCurvatureGradient01L1`), not a strengthening. -/
theorem exists_eLpNorm_wick_integral_sq_norm_curlDiv_jumpField_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : YMHSetting n 𝔤 V) {Ω : Type*} [mΩ : MeasurableSpace Ω]
      {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
      {W : Ω → ℝ → TestDual (OneFormVal 𝔤)} {a σ : ℝ} {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤}
      {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
      {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {t p : ℝ}
      {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} (i : Fin 2)
      {U : Torus2 × Ω → OneFormVal 𝔤},
      IsCylindricalWiener 𝓕 P W → 0 ≤ a → a < σ →
      IsYMFlowOn S (Ioc a σ) Bm →
      IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ →
      IsYMFlowOn S (Icc σ (a + 2)) Bp →
      IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm →
      IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp →
      (∀ t ∈ Ioc σ (a + 2), ∀ x z,
        Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z))) →
      (∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
        Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z)) →
      σ < t → t ≤ a + 2 →
      (∀ x, ∀ s ∈ Ioo a σ, ∀ y v,
        K x s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
        K x s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x) →
      AEStronglyMeasurable U ((volume : Measure Torus2).prod P) →
      (∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
          noisePathIntegral (W ω) (K x) w.1 w.2 - U (x, ω)) 2 P)
        ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) →
      2 ≤ p →
      Integrable (fun ω => ∫ x, ‖U (x, ω) i‖ ^ 2) P ∧
        MemLp (fun ω => (∫ x, ‖U (x, ω) i‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω') i‖ ^ 2) ∂P)
          (ENNReal.ofReal p) P ∧
        eLpNorm (fun ω => (∫ x, ‖U (x, ω) i‖ ^ 2) - ∫ ω', (∫ x, ‖U (x, ω') i‖ ^ 2) ∂P)
          (ENNReal.ofReal p) P ≤
          ENNReal.ofReal (C * p *
            Real.exp (8 * ‖S.bracket.toContinuousBilinearMap‖ *
              ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
                ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)) *
            (1 + weightedCurvatureGradient01L1 S S.bracket Bp σ t) ^ 2 *
            Real.sqrt (σ - a) / (t - σ)) := by
  obtain ⟨C, hC, hdet⟩ :=
    exists_setIntegral_sum_sq_integral_inner_clm_terminalGradient_jumpKernel_le
      (n := n) (𝔤 := 𝔤) (V := V)
  let E := OneFormVal 𝔤
  let N : ℝ := (Module.finrank ℝ E : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  refine ⟨24 * Real.sqrt (2 * (C * N ^ 2 * 16)), by positivity, ?_⟩
  intro S Ω mΩ 𝓕 P _ W a σ Bm Bp qm qp Kp Q t p K i U
    hW ha haσ hBm hInt hBp hqm hqp hKp hQ hσt ht hK hU hlim hp
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨C₀, _, hbound⟩ :=
    exists_norm_curlDivKernel_jump_le_uniform S hBm hInt hBp hqm hqp hKp hQ ht'
  have hSmooth (x : Torus2) :=
    contDiffOn_curlDivKernel_jump_source S hBp hqm hqp hKp hQ ht' x (hK x)
  have hcont := continuous_curlDivKernel_jump_target S hBp hqm hqp hKp hQ ht' hK
  let e := stdOrthonormalBasis ℝ E
  let π : E →L[ℝ] 𝔤 := PiLp.proj 2 _ i
  let β : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 →L[ℝ] ℝ :=
    fun _ => (innerSL ℝ (E := 𝔤)).bilinearComp π π
  have hβeval (x : Torus2) (u v : E) : β x u v = inner ℝ (u i) (v i) := rfl
  have hβM (x : Torus2) := (β x).opNorm_le_bound₂ zero_le_one fun u v => by
    rw [hβeval x, one_mul]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (PiLp.norm_apply_le _ _) (PiLp.norm_apply_le _ _)
        (norm_nonneg _) (norm_nonneg _))
  obtain ⟨hIntegrable, hMem, hMoment⟩ := hW.eLpNorm_sub_integral_bilinear_windowField_le
    ha haσ hSmooth hSmooth (fun x => hbound x (hK x)) (fun x => hbound x (hK x))
    hcont hcont hU hU hlim hlim (β := β) aestronglyMeasurable_const hβM e (one_le_two.trans hp)
  simp only [hβeval, real_inner_self_eq_norm_sq] at hIntegrable hMem
  obtain ⟨L₀, L₁, hL, hLnorm⟩ := exists_curlDiv_gradient_combinations (𝔤 := 𝔤)
  let Λ := π.comp (L₀.coprod L₁)
  have hΛ : ‖Λ‖ ≤ 2 := by
    refine Λ.opNorm_le_bound (by norm_num) fun v => ?_
    change ‖(L₀ v.1 + L₁ v.2) i‖ ≤ _
    calc
      _ ≤ ‖L₀ v.1 + L₁ v.2‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖L₀ v.1‖ + ‖L₁ v.2‖ := norm_add_le _ _
      _ ≤ 2 * ‖v‖ := by
        rw [(hLnorm v.1).1, (hLnorm v.2).2, two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
  let G := curvatureTerminalGradientKernel S Bp Q
  have hColumn (x : Torus2) (s : ℝ) (y : Torus2) (hs : s ∈ Ioo a σ) (v : E) :
      K x s y v i = Λ (G 0 s y t x v, G 1 s y t x v) := by
    have hk := curlDivKernel_jump_eq_terminalGradientKernel
      S hBp hqm hqp hKp hQ ht' x (hK x) s hs y v
    have hvector : K x s y v = L₀ (G 0 s y t x v) + L₁ (G 1 s y t x v) := by
      apply PiLp.ext
      exact Fin.forall_fin_two.mpr ⟨hk.1.trans (hL _ _).1.symm, hk.2.trans (hL _ _).2.symm⟩
    exact congrArg (fun w : E => w i) hvector
  let D : Set (ℝ × Torus2) := Prod.fst ⁻¹' Ioo a σ
  let f (z : (ℝ × Torus2) × (ℝ × Torus2)) :=
    ∑ l, ∑ j, (∫ x, inner ℝ
      (Λ (G 0 z.1.1 z.1.2 t x (e l), G 1 z.1.1 z.1.2 t x (e l)))
      (Λ (G 0 z.2.1 z.2.2 t x (e j), G 1 z.2.1 z.2.2 t x (e j)))) ^ 2
  have hD : MeasurableSet D := measurableSet_Ioo.preimage measurable_fst
  have hKernel :
      (∫ z in D ×ˢ D, ∑ l, ∑ j,
        (∫ x, β x (K x z.1.1 z.1.2 (e l)) (K x z.2.1 z.2.2 (e j))) ^ 2) =
      ∫ z in D ×ˢ D, f z :=
    setIntegral_congr_fun (hD.prod hD) fun z hz => by
      simp only [f, hβeval, hColumn _ _ _ hz.1, hColumn _ _ _ hz.2]
  rw [hKernel] at hMoment
  have hdet' := (hdet S Λ e hBm hInt hBp hqm hqp hKp hQ haσ hσt ht).2
  rw [Fintype.card_fin] at hdet'
  let J := 8 * ‖S.bracket.toContinuousBilinearMap‖ *
    ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
      ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖)
  let H := 1 + weightedCurvatureGradient01L1 S S.bracket Bp σ t
  let A := Real.exp J * H ^ 2 * Real.sqrt (σ - a) / (t - σ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hDim : (Module.finrank ℝ E : ℝ) ≤ N := by dsimp [N]; linarith
  have hExp : Real.exp J ^ 2 = Real.exp (2 * J) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hBound : (∫ z in D ×ˢ D, f z) ≤ (C * N ^ 2 * 16) * A ^ 2 := by
    refine hdet'.trans ?_
    rw [show 16 * ‖S.bracket.toContinuousBilinearMap‖ *
      ((∫ r in a..σ, ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) +
        ∫ r in σ..t, ⨆ z : Torus2, ‖curvature S (Bp r) z 0 1‖) =
        2 * J by dsimp only [J]; ring]
    calc
      _ ≤ C * N ^ 2 * (2 : ℝ) ^ 4 * Real.exp (2 * J) * H ^ 4 * (σ - a) / (t - σ) ^ 2 := by
        gcongr
      _ = _ := by
        dsimp only [A]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr haσ.le), hExp]
        ring
  simp only [hβeval, real_inner_self_eq_norm_sq] at hMoment
  refine ⟨hIntegrable, hMem, hMoment.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  calc
    _ ≤ 24 * p * Real.sqrt (2 * ((C * N ^ 2 * 16) * A ^ 2)) := by gcongr
    _ = _ := by
      rw [← mul_assoc (2 : ℝ), Real.sqrt_mul (by positivity), Real.sqrt_sq hA]
      dsimp only [A, J, H]
      ring

end JumpCurlDivMoments

/-! ## The curl as a combination of terminal gradients (#107, U_curl) -/

section JumpCurlDivTerminalGradients

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (U-D1; L12471–12479, L13973, kernel level, no smoothness). For any connection `A`,
any column family `Qc` and any field point `x`: if `Kc` is a curl/div column map
(`Kc v = (curl_A(Qc v)(x), −∇_A^*(Qc v)(x))`) and `Kg k` are the frozen-`covD` gradient column
maps (`(Kg k v)ᵢ = ∇^k_A (Qc v)ᵢ (x)`, the `hK` form of `cross_term_expansion`), then
`Kc v = (Kg 0 v)₁ − (Kg 1 v)₀` in slot `0` and `(Kg 0 v)₀ + (Kg 1 v)₁` in slot `1`. Route:
unfold `covariantCurl` (`covD 0 (·₁) − covD 1 (·₀)`, by `rfl`) and `covCodiff`
(`−Σⱼ covD j (·ⱼ)`), `Fin.sum_univ_two`, `neg_neg`. -/
private theorem curlDiv_column_eq_covD_gradient (S : YMHSetting n 𝔤 V) (A : Torus2 → OneFormVal 𝔤)
    (Qc : Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤) (x : Torus2)
    {Kc : OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤} {Kg : Fin 2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKc : ∀ v, Kc v 0 = covariantCurl S A (fun x' => Qc x' v) x ∧
      Kc v 1 = -covCodiff S.bracket A (fun x' => Qc x' v) x)
    (hKg : ∀ k v i, Kg k v i = covD S.bracket A k (fun x' => Qc x' v i) x) (v : OneFormVal 𝔤) :
    Kc v 0 = Kg 0 v 1 - Kg 1 v 0 ∧ Kc v 1 = Kg 0 v 0 + Kg 1 v 1 := by
  obtain ⟨h0, h1⟩ := hKc v
  refine ⟨h0.trans ?_, h1.trans ?_⟩
  · simp only [covariantCurl, hKg]
  · simp only [covCodiff, Fin.sum_univ_two, neg_neg, hKg]

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- Internal (U-D2; L13983–14029 with the jump, L14008: `U_curl = Λ(U⁰, U¹)` for the window
fields, every family of versions, W5). Let `U` be any version of the curl/div jump field (kernel
`K_x` of `exists_stronglyMeasurable_curlDiv_jumpField`) and `Uᵏ` any versions of the gradient
jump fields with the frozen-`covD` kernels `Kgᵏ_x` (the `hK` form of `cross_term_expansion`,
`B = Bp`). At every `x`, a.s., and on one full-measure `ω`-event for a.e. `x`:
`U(x)₀ = U⁰(x)₁ − U¹(x)₀` and `U(x)₁ = U⁰(x)₀ + U¹(x)₁`. Route: U-D0 (`Λ`), U-D1 at each
`(x, s, y)` with `s ∈ (a, σ)` gives `K_x = Σₖ Λₖ ∘ Kgᵏ_x` there (`ContinuousLinearMap.ext`,
`PiLp.ext`, `Fin.forall_fin_two`); smoothness of `Kgᵏ_x` on `(a, σ) × 𝕋²` by
`eq_curvatureTerminalGradientKernel_of_covD_jump` (J4c) and
`contDiffOn_terminalGradient_jumpKernel_source` (`ContDiffOn.congr`); then U-C1 at each `x` and
U-C2, read in components by U-D0. No `Bm` hypothesis and no kernel bound are used. -/
theorem IsCylindricalWiener.curlDiv_jumpField_eq_terminalGradient
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2)
    {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ x, ∀ s ∈ Ioo a σ, ∀ y v,
      K x s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K x s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x)
    {Kg : Fin 2 → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKg : ∀ k x, ∀ s ∈ Ioo a σ, ∀ y v i,
      Kg k x s y v i = covD S.bracket (Bp t) k (fun x' => Q s y t x' v i) x)
    {U : Torus2 × Ω → OneFormVal 𝔤} {Ug : Fin 2 → Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hUg : ∀ k, AEStronglyMeasurable (Ug k) ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K x) w.1 w.2 - U (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    (hglim : ∀ k x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (Kg k x) w.1 w.2 - Ug k (x, ω)) 2 P)
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0)) :
    (∀ x, ∀ᵐ ω ∂P, U (x, ω) 0 = Ug 0 (x, ω) 1 - Ug 1 (x, ω) 0 ∧
        U (x, ω) 1 = Ug 0 (x, ω) 0 + Ug 1 (x, ω) 1) ∧
      ∀ᵐ ω ∂P, ∀ᵐ x ∂(volume : Measure Torus2),
        U (x, ω) 0 = Ug 0 (x, ω) 1 - Ug 1 (x, ω) 0 ∧
          U (x, ω) 1 = Ug 0 (x, ω) 0 + Ug 1 (x, ω) 1 := by
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨L₀, L₁, hL, _⟩ := exists_curlDiv_gradient_combinations (𝔤 := 𝔤)
  let Λ : Fin 2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤 := ![L₀, L₁]
  have hKernel (x : Torus2) (s : ℝ) (hs : s ∈ Ioo a σ) (y : Torus2) :
      K x s y = ∑ k, (Λ k).comp (Kg k x s y) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [Fin.sum_univ_two, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply]
    apply PiLp.ext
    have h := curlDiv_column_eq_covD_gradient S (Bp t) (Q s y t) x
      (hK x s hs y) (fun k => hKg k x s hs y) v
    have hParts := hL (Kg 0 x s y v) (Kg 1 x s y v)
    exact Fin.forall_fin_two.mpr ⟨h.1.trans hParts.1.symm, h.2.trans hParts.2.symm⟩
  have hSmooth (k : Fin 2) (x : Torus2) :
      ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => Kg k x z.1 (torusProj z.2))
        (Ioo a σ ×ˢ univ) := by
    refine (contDiffOn_terminalGradient_jumpKernel_source S hBp hqm hqp hKp hQ k ht' x).congr ?_
    intro z hz
    exact eq_curvatureTerminalGradientKernel_of_covD_jump S hBp hqm hqp hKp hQ k ht'
      (hKg k) x z.1 hz.1 (torusProj z.2)
  have hComponents (z : Torus2 × Ω) (hz : U z = ∑ k, Λ k (Ug k z)) :
      U z 0 = Ug 0 z 1 - Ug 1 z 0 ∧ U z 1 = Ug 0 z 0 + Ug 1 z 1 := by
    rw [hz, Fin.sum_univ_two]
    exact hL _ _
  refine ⟨fun x => ?_, ?_⟩
  · exact (hW.ae_eq_sum_clm_of_tendsto_eLpNorm_window ha haσ Λ (fun k => hSmooth k x)
      (hKernel x) (fun k => hglim k x) (hlim x)).mono fun ω hω => hComponents (x, ω) hω
  · exact (hW.ae_eq_sum_clm_windowField ha haσ Λ hSmooth hKernel hUg hU hglim hlim).2.mono
      fun ω hω => hω.mono fun x hx => hComponents (x, ω) hx

/-- Internal (U-D3; L14008–14021, the forecast cross term on a common event, jump case, W5).
In the setting of U-D2, with the pre-jump flow on `Ioc a σ` and the integrability of its
curvature sup (as the curl/div lemmas of `JumpCurlDiv`), and any `G ∈ L²(𝕋²; 𝔤)` (in the
source `G = F^{12}_{B(t)}`): almost surely the three pairings are integrable in `x` and
`∫_x ⟨G, U(x)₀⟩ = ∫_x ⟨G, U⁰(x)₁⟩ − ∫_x ⟨G, U¹(x)₀⟩`. The consumer then bounds the left side by
`Section10Draft.cross_term_expansion` at `(k, j) = (0, 1)` and `(1, 0)` and the triangle
inequality in `L^p(Ω)`. Route: U-D2 (common event); `MemLp` of the three fields on `vol ⊗ P`:
`IsCylindricalWiener.memLp_windowField` with the inputs of
`IsCylindricalWiener.integral_integral_sq_norm_curlDiv_jumpField_eq` for `U`, and
`IsCylindricalWiener.memLp_terminalGradient_jumpField` after W1b
(`tendsto_eLpNorm_noisePathIntegral_window_congr` with J4c) for `Uᵏ`; a.e. `ω`-sections in
`L²(vol)` (`integrable_prod_iff'` on `‖·‖²`); Cauchy–Schwarz (`norm_inner_le_norm`,
`PiLp.norm_apply_le`, `MemLp.integrable_mul` on norms); then `integral_congr_ae` and
`integral_sub`. -/
theorem IsCylindricalWiener.ae_integral_inner_curl_jumpField_eq_sub
    (S : YMHSetting n 𝔤 V) {W : Ω → ℝ → TestDual (OneFormVal 𝔤)}
    (hW : IsCylindricalWiener 𝓕 P W) {a σ : ℝ} (ha : 0 ≤ a) (haσ : a < σ)
    {Bm Bp : ℝ → Torus2 → OneFormVal 𝔤} (hBm : IsYMFlowOn S (Ioc a σ) Bm)
    (hInt : IntervalIntegrable (fun r => ⨆ z : Torus2, ‖curvature S (Bm r) z 0 1‖) volume a σ)
    (hBp : IsYMFlowOn S (Icc σ (a + 2)) Bp)
    {qm qp : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hqm : IsCovHeatKernelCurv S S.bracket (σ - a) (fun τ => Bm (a + τ)) qm)
    (hqp : IsCovHeatKernelCurv S S.bracket (a + 2 - σ) (fun τ => Bp (σ + τ)) qp)
    {Kp : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKp : ∀ t ∈ Ioc σ (a + 2), ∀ x z,
      Tendsto (fun r => qp r z (t - σ) x) (𝓝[>] 0) (𝓝 (Kp t x z)))
    {Q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hQ : ∀ s ∈ Ioo a σ, ∀ y, ∀ t ∈ Ioc σ (a + 2), ∀ x,
      Q s y t x = ∫ z, (Kp t x z).comp (qm (s - a) y (σ - a) z))
    {t : ℝ} (hσt : σ < t) (ht : t ≤ a + 2)
    {K : Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hK : ∀ x, ∀ s ∈ Ioo a σ, ∀ y v,
      K x s y v 0 = covariantCurl S (Bp t) (fun x' => Q s y t x' v) x ∧
      K x s y v 1 = -covCodiff S.bracket (Bp t) (fun x' => Q s y t x' v) x)
    {Kg : Fin 2 → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hKg : ∀ k x, ∀ s ∈ Ioo a σ, ∀ y v i,
      Kg k x s y v i = covD S.bracket (Bp t) k (fun x' => Q s y t x' v i) x)
    {U : Torus2 × Ω → OneFormVal 𝔤} {Ug : Fin 2 → Torus2 × Ω → OneFormVal 𝔤}
    (hU : AEStronglyMeasurable U ((volume : Measure Torus2).prod P))
    (hUg : ∀ k, AEStronglyMeasurable (Ug k) ((volume : Measure Torus2).prod P))
    (hlim : ∀ x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (K x) w.1 w.2 - U (x, ω)) 2 P) ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    (hglim : ∀ k x, Tendsto (fun w : ℝ × ℝ => eLpNorm (fun ω =>
        noisePathIntegral (W ω) (Kg k x) w.1 w.2 - Ug k (x, ω)) 2 P)
      ((𝓝[>] a) ×ˢ (𝓝[<] σ)) (𝓝 0))
    {G : Torus2 → 𝔤} (hG : MemLp G 2 (volume : Measure Torus2)) :
    ∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (G x) (U (x, ω) 0)) ∧
      Integrable (fun x => inner ℝ (G x) (Ug 0 (x, ω) 1)) ∧
      Integrable (fun x => inner ℝ (G x) (Ug 1 (x, ω) 0)) ∧
      (∫ x, inner ℝ (G x) (U (x, ω) 0)) =
        (∫ x, inner ℝ (G x) (Ug 0 (x, ω) 1)) - ∫ x, inner ℝ (G x) (Ug 1 (x, ω) 0) := by
  have ht' : t ∈ Ioc σ (a + 2) := ⟨hσt, ht⟩
  obtain ⟨C, _, hbound⟩ :=
    exists_norm_curlDivKernel_jump_le_uniform S hBm hInt hBp hqm hqp hKp hQ ht'
  have hSmooth (x : Torus2) :=
    contDiffOn_curlDivKernel_jump_source S hBp hqm hqp hKp hQ ht' x (hK x)
  have hcont := continuous_curlDivKernel_jump_target S hBp hqm hqp hKp hQ ht' hK
  have hMem := hW.memLp_windowField ha haσ hSmooth (fun x => hbound x (hK x)) hcont hU hlim
  have hMemGrad (k : Fin 2) : MemLp (Ug k) 2 ((volume : Measure Torus2).prod P) := by
    have hGradEq := eq_curvatureTerminalGradientKernel_of_covD_jump S hBp hqm hqp hKp hQ
      k ht' (hKg k)
    exact hW.memLp_terminalGradient_jumpField S ha haσ hBm hInt hBp hqm hqp hKp hQ
      hσt ht k (hUg k) fun x =>
        tendsto_eLpNorm_noisePathIntegral_window_congr haσ (hGradEq x) (hglim k x)
  have hPair {F : Torus2 × Ω → OneFormVal 𝔤}
      (hF : MemLp F 2 ((volume : Measure Torus2).prod P)) (i : Fin 2) :
      ∀ᵐ ω ∂P, Integrable (fun x => inner ℝ (G x) (F (x, ω) i)) :=
    ae_integrable_inner_section_of_memLp_prod
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).comp_memLp' hF) hG
  have hEq :=
    (hW.curlDiv_jumpField_eq_terminalGradient S ha haσ hBp hqm hqp hKp hQ hσt ht
      hK hKg hU hUg hlim hglim).2
  filter_upwards [hPair hMem 0, hPair (hMemGrad 0) 1, hPair (hMemGrad 1) 0, hEq]
    with ω hCurl hGrad₀ hGrad₁ hω
  refine ⟨hCurl, hGrad₀, hGrad₁, ?_⟩
  refine (integral_congr_ae ?_).trans (integral_sub hGrad₀ hGrad₁)
  filter_upwards [hω] with x hx
  rw [hx.1, inner_sub_right]

end JumpCurlDivTerminalGradients

end YangMillsGlobal
