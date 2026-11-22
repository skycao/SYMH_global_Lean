module

public import YangMillsGlobal.YMFlow.RoughBackgroundCovariantRemainder
public import YangMillsGlobal.YMFlow.RoughBackgroundMild
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.NormNum
import YangMillsGlobal.Heat.HigherCovariantCommutation
public import YangMillsGlobal.Heat.HigherCurvatureKernelGradients
public import YangMillsGlobal.Prelim.GeometricIdentities
public import YangMillsGlobal.YMFlow.RoughBackgroundRegularity
public import YangMillsGlobal.YMFlow.RoughBackgroundWeightedSecondJetTrace
import YangMillsGlobal.YMFlow.FlowCalculus
import Mathlib.Tactic.Module

/-! # Weighted covariant Hessian of the rough mild trajectory

The same weighted jets give both the zero trace and the covariant second-derivative
bound used in the force estimate.
-/

public section

open Set

namespace YangMillsGlobal

section WeightedCovariantHessianPath

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable local instance : NormedAddCommGroup ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

noncomputable local instance : NormedSpace ℝ ((Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ)

/-- Pointwise value of the critically weighted covariant Hessian entry `(i, j, k)`,
from the weighted value `w₀`, weighted first jet `w₁`, the weighted `∂_j u` jet `y`,
the connection `b` and its derivative `db k j = ∂_k B_j`. -/
@[expose] noncomputable def weightedCovariantHessianEntry (S : YMHSetting n 𝔤 V) (s : ℝ)
    (b : OneFormVal 𝔤) (db : Fin 2 → Fin 2 → 𝔤) (w₀ : OneFormVal 𝔤)
    (w₁ : (Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤)
    (y : Fin 2 → (Fin 2 → ℝ) →L[ℝ] OneFormVal 𝔤) (i j k : Fin 2) : 𝔤 :=
  y j (Pi.single k 1) i
    + s ^ (1 / 2 : ℝ) • (S.bracket (b k) (w₁ (Pi.single j 1) i)
        + S.bracket (b j) (w₁ (Pi.single k 1) i))
    + s • (S.bracket (db k j + S.bracket (b k) (b j)) (w₀ i)
        + S.bracket (b j) (S.bracket (b k) (w₀ i)))

theorem exists_continuous_weightedCovariantHessian_of_zeroTrace_jets
    (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 ≤ T)
    (b : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (db : Fin 2 → Fin 2 → C(Icc (0 : ℝ) T, C(Torus2, 𝔤)))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (Y : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)))
    (hY₀ : ∀ j, Y j ⟨0, le_rfl, hT⟩ = 0) :
    ∃ H : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤)))),
      H ⟨0, le_rfl, hT⟩ = 0 ∧
      ∀ (s : Icc (0 : ℝ) T) (x : Torus2) (i j k : Fin 2),
        H s x i j k = weightedCovariantHessianEntry S s (b s x)
          (fun k j => db k j s x) ((U s).1 x) ((U s).2 x)
          (fun j => (Y j s).1.2 x) i j k := by
  have hBr {f g : Icc (0 : ℝ) T × Torus2 → 𝔤}
      (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun a => S.bracket (f a) (g a)) :=
    (S.bracket.toContinuousBilinearMap.continuous.comp hf).clm_apply hg
  have hs : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hsq : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => (p.1 : ℝ) ^ (1 / 2 : ℝ)) :=
    (Real.continuous_rpow_const (by norm_num)).comp hs
  have hw₀ (i : Fin 2) : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => (U p.1).1 p.2 i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp
      (continuous_eval.comp (((U.continuous.fst).comp continuous_fst).prodMk continuous_snd))
  have hw₁ (e : Fin 2 → ℝ) (i : Fin 2) :
      Continuous (fun p : Icc (0 : ℝ) T × Torus2 => (U p.1).2 p.2 e i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) e).continuous.comp
        (continuous_eval.comp (((U.continuous.snd).comp continuous_fst).prodMk continuous_snd)))
  have hy (j : Fin 2) (e : Fin 2 → ℝ) (i : Fin 2) :
      Continuous (fun p : Icc (0 : ℝ) T × Torus2 => (Y j p.1).1.2 p.2 e i) := by
    have h2 : Continuous (fun s : Icc (0 : ℝ) T => (Y j s).1.2) :=
      (continuous_subtype_val.comp (Y j).continuous).snd
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).continuous.comp
      ((ContinuousLinearMap.apply ℝ (OneFormVal 𝔤) e).continuous.comp
        (continuous_eval.comp ((h2.comp continuous_fst).prodMk continuous_snd)))
  have hb' (j : Fin 2) : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => b p.1 p.2 j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).continuous.comp
      (continuous_eval.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd))
  have hdb (k j : Fin 2) : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => db k j p.1 p.2) :=
    continuous_eval.comp (((db k j).continuous.comp continuous_fst).prodMk continuous_snd)
  have hEntry (i j k : Fin 2) : Continuous (fun p : Icc (0 : ℝ) T × Torus2 =>
      weightedCovariantHessianEntry S p.1 (b p.1 p.2) (fun k j => db k j p.1 p.2)
        ((U p.1).1 p.2) ((U p.1).2 p.2) (fun j => (Y j p.1).1.2 p.2) i j k) := by
    unfold weightedCovariantHessianEntry
    refine ((hy j _ i).add ?_).add ?_
    · exact hsq.smul ((hBr (hb' k) (hw₁ _ i)).add (hBr (hb' j) (hw₁ _ i)))
    · exact hs.smul (((hBr ((hdb k j).add (hBr (hb' k) (hb' j))) (hw₀ i)).add
        (hBr (hb' j) (hBr (hb' k) (hw₀ i)))))
  let F : C(Icc (0 : ℝ) T × Torus2, OneFormVal (OneFormVal (OneFormVal 𝔤))) :=
    ⟨fun p => WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => WithLp.toLp 2 fun k =>
        weightedCovariantHessianEntry S p.1 (b p.1 p.2) (fun k j => db k j p.1 p.2)
          ((U p.1).1 p.2) ((U p.1).2 p.2) (fun j => (Y j p.1).1.2 p.2) i j k, by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal (OneFormVal 𝔤))).comp
        (continuous_pi fun i => ?_)
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => OneFormVal 𝔤)).comp
        (continuous_pi fun j => ?_)
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => 𝔤)).comp
        (continuous_pi fun k => hEntry i j k)⟩
  refine ⟨ContinuousMap.curry F, ?_, fun s x i j k => rfl⟩
  apply ContinuousMap.ext
  intro x
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  apply PiLp.ext
  intro k
  simp [F, ContinuousMap.curry_apply, weightedCovariantHessianEntry, hY₀,
    Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)]

/-- Components of the spatial derivative of a `C¹` jet. -/
theorem torusPartial_component_of_torusC1
    (J : torusC1Submodule (OneFormVal 𝔤)) (i j : Fin 2) (x : Torus2) :
    torusPartial j (fun y => J.1.1 y i) x = torusPartial j J.1.1 x i := by
  obtain ⟨y, rfl⟩ := torusProj_surjective x
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have h : HasFDerivAt ((fun z => J.1.1 z i) ∘ torusProj)
      (L.comp (J.1.2 (torusProj y))) y := L.hasFDerivAt.comp y (J.2 y)
  rw [torusPartial_torusProj h.differentiableAt, h.fderiv,
    torusPartial_eq_torusC1Submodule_snd J j]
  rfl

/-- Unweighted expansion of the covariant Hessian entry into flat second derivatives
and lower-order terms. -/
theorem covariantHessianOneForm_bracket_expand
    (S : YMHSetting n 𝔤 V) {A u : Torus2 → OneFormVal 𝔤}
    (hA : ∀ j, Differentiable ℝ ((fun y => A y j) ∘ torusProj))
    (hu : ∀ i, Differentiable ℝ ((fun y => u y i) ∘ torusProj))
    (hdu : ∀ i j, Differentiable ℝ (torusPartial j (fun y => u y i) ∘ torusProj))
    (x : Torus2) (i j k : Fin 2) :
    covariantHessianOneForm S.bracket A u x i j k =
      torusPartial k (torusPartial j (fun y => u y i)) x
        + S.bracket (A x k) (torusPartial j (fun y => u y i) x)
        + S.bracket (A x j) (torusPartial k (fun y => u y i) x)
        + S.bracket (torusPartial k (fun y => A y j) x + S.bracket (A x k) (A x j)) (u x i)
        + S.bracket (A x j) (S.bracket (A x k) (u x i)) := by
  have hBr : Differentiable ℝ ((fun y => S.bracket (A y j) (u y i)) ∘ torusProj) :=
    (S.bracket.toContinuousBilinearMap.differentiable.comp (hA j)).clm_apply (hu i)
  have h1 : (fun z => covariantGradientOneForm S.bracket A u z i j) =
      fun z => torusPartial j (fun y => u y i) z + S.bracket (A z j) (u z i) := rfl
  have hb : covD S.bracket A k (fun y => S.bracket (A y j) (u y i)) x =
      S.bracket (covD S.bracket A k (fun y => A y j) x) (u x i)
        + S.bracket (A x j) (covD S.bracket A k (fun y => u y i) x) :=
    covD_bracket_apply S A (hA j) (hu i) k x
  rw [Proofs.covariantHessianOneForm_apply, h1,
    Proofs.covD_add_of_differentiable S.bracket A (hdu i j) hBr k x, hb]
  simp only [covD, map_add]
  abel

/-- Weighted pointwise identity: the assembled weighted entry is
`s^(1+κ/2)` times the actual covariant Hessian entry. -/
theorem weightedCovariantHessianEntry_eq_smul_covariantHessianOneForm
    (S : YMHSetting n 𝔤 V) {κ s : ℝ} (hs : 0 < s) {B : Torus2 → OneFormVal 𝔤}
    (hB : ∀ j, Differentiable ℝ ((fun y => B y j) ∘ torusProj))
    (J : torusC1Submodule (OneFormVal 𝔤)) (P : Fin 2 → torusC1Submodule (OneFormVal 𝔤))
    (hP : ∀ j, (P j).1.1 = torusFirstJetPartialCLM j J)
    (x : Torus2) (i j k : Fin 2) :
    weightedCovariantHessianEntry S s (B x) (fun k j => torusPartial k (fun y => B y j) x)
      ((roughJetWeight (κ / 2) s J).1 x) ((roughJetWeight (κ / 2) s J).2 x)
      (fun j => ((s ^ (1 + κ / 2) : ℝ) • P j).1.2 x) i j k =
    (s ^ (1 + κ / 2) : ℝ) • covariantHessianOneForm S.bracket B J.1.1 x i j k := by
  let L (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i
  have hu : ∀ i, Differentiable ℝ ((fun y => J.1.1 y i) ∘ torusProj) := fun i y =>
    ((L i).hasFDerivAt.comp y (J.2 y)).differentiableAt
  have hjet : ∀ i j, torusPartial j (fun y => J.1.1 y i) = fun y => (P j).1.1 y i := by
    intro i j; funext y
    rw [torusPartial_component_of_torusC1, hP, torusFirstJetPartialCLM_apply]
  have hdu : ∀ i j, Differentiable ℝ (torusPartial j (fun y => J.1.1 y i) ∘ torusProj) := by
    intro i j; rw [hjet]
    exact fun y => ((L i).hasFDerivAt.comp y ((P j).2 y)).differentiableAt
  have e1 : ∀ j, torusPartial j (fun y => J.1.1 y i) x = J.1.2 x (Pi.single j 1) i := by
    intro j
    rw [torusPartial_component_of_torusC1, torusPartial_eq_torusC1Submodule_snd]
  have e2 : torusPartial k (torusPartial j (fun y => J.1.1 y i)) x
      = (P j).1.2 x (Pi.single k 1) i := by
    rw [hjet, torusPartial_component_of_torusC1 (P j) i k x,
      torusPartial_eq_torusC1Submodule_snd]
  have h1 : s ^ (1 / 2 : ℝ) * s ^ (κ / 2 + 1 / 2) = s ^ (1 + κ / 2) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have h2 : s * s ^ (κ / 2) = s ^ (1 + κ / 2) := by
    calc s * s ^ (κ / 2) = s ^ (1 : ℝ) * s ^ (κ / 2) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hs]
  rw [covariantHessianOneForm_bracket_expand S hB hu hdu x i j k, e2, e1 j, e1 k]
  simp only [weightedCovariantHessianEntry, roughJetWeight, Submodule.coe_smul,
    Prod.smul_fst, Prod.smul_snd, ContinuousMap.smul_apply,
    ContinuousLinearMap.smul_apply, PiLp.smul_apply, map_smul, smul_add, smul_smul,
    LinearMap.smul_apply, h1, h2]
  module

/-- Packaging of the actual background on the closed slab `[0,T]` as a continuous path
of continuous fields. -/
@[expose] noncomputable def backgroundSlabPacking {T : ℝ}
    (B : ℝ → Torus2 → OneFormVal 𝔤)
    (hB : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => B p.1 p.2)) :
    C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)) :=
  ContinuousMap.curry ⟨fun p => B p.1 p.2, hB⟩

/-- Packaging of the actual first partials `∂_k B_j` on the closed slab. -/
@[expose] noncomputable def backgroundSlabPartialPacking {T : ℝ}
    (B : ℝ → Torus2 → OneFormVal 𝔤) (k j : Fin 2)
    (hdB : Continuous (fun p : Icc (0 : ℝ) T × Torus2 =>
      torusPartial k (fun y => B p.1 y j) p.2)) :
    C(Icc (0 : ℝ) T, C(Torus2, 𝔤)) :=
  ContinuousMap.curry ⟨fun p => torusPartial k (fun y => B p.1 y j) p.2, hdB⟩

theorem backgroundSlabPacking_apply {T : ℝ} (B : ℝ → Torus2 → OneFormVal 𝔤)
    (hB : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => B p.1 p.2))
    (s : Icc (0 : ℝ) T) (x : Torus2) :
    backgroundSlabPacking B hB s x = B s x := rfl

theorem backgroundSlabPartialPacking_apply {T : ℝ} (B : ℝ → Torus2 → OneFormVal 𝔤)
    (k j : Fin 2)
    (hdB : Continuous (fun p : Icc (0 : ℝ) T × Torus2 =>
      torusPartial k (fun y => B p.1 y j) p.2))
    (s : Icc (0 : ℝ) T) (x : Torus2) :
    backgroundSlabPartialPacking B k j hdB s x
      = torusPartial k (fun y => B s y j) x := rfl

/-- Uniform pointwise second-jet bound for the actual covariant Hessian, obtained from the
compact continuous weighted jets `U`, `Y` and the actual `B` on its closed slab.
`J s` is the first jet of `u s` and `P j s` the first jet of `∂_j u s`; they are the same
`W`/`Y` witnesses as in the Duhamel/weighted-jet construction: `U s` is the `(κ/2)`-weighted
jet of `J s` and `Y j s = s^(1+κ/2) • P j s` for `s > 0`. -/
theorem exists_secondJetNormBound_of_weightedCovariantHessianJets
    (S : YMHSetting n 𝔤 V) {κ T : ℝ} (hT : 0 ≤ T)
    {B u : ℝ → Torus2 → OneFormVal 𝔤}
    (hB2 : ∀ s ∈ Ioc 0 T, ContDiff ℝ 2 (B s ∘ torusProj))
    (hBc : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => B p.1 p.2))
    (hdBc : ∀ k j : Fin 2, Continuous (fun p : Icc (0 : ℝ) T × Torus2 =>
      torusPartial k (fun y => B p.1 y j) p.2))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (Y : Fin 2 → C(Icc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)))
    (hY₀ : ∀ j, Y j ⟨0, le_rfl, hT⟩ = 0)
    (J : ℝ → torusC1Submodule (OneFormVal 𝔤))
    (P : Fin 2 → ℝ → torusC1Submodule (OneFormVal 𝔤))
    (hJ : ∀ s ∈ Ioc 0 T, ⇑(J s).1.1 = u s)
    (hP : ∀ s ∈ Ioc 0 T, ∀ j, (P j s).1.1 = torusFirstJetPartialCLM j (J s))
    (hU : ∀ s : Icc (0 : ℝ) T, 0 < (s : ℝ) → U s = roughJetWeight (κ / 2) s (J s))
    (hY : ∀ (j : Fin 2) (s : Icc (0 : ℝ) T), 0 < (s : ℝ) →
      Y j s = ((s : ℝ) ^ (1 + κ / 2) : ℝ) • P j s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioc 0 T, ∀ l i j x,
      ‖covD S.bracket (B s) l (covD S.bracket (B s) i (fun y => u s y j)) x‖ ≤
        M * s ^ (-((2 + κ) / 2)) := by
  let b := backgroundSlabPacking B hBc
  let db (k j : Fin 2) := backgroundSlabPartialPacking B k j (hdBc k j)
  obtain ⟨H, -, hH⟩ := exists_continuous_weightedCovariantHessian_of_zeroTrace_jets
    S hT b db U Y hY₀
  have hcont : Continuous (fun p : Icc (0 : ℝ) T × Torus2 => H p.1 p.2) :=
    (ContinuousMap.uncurry H).continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M₀ 0, le_max_right _ _, ?_⟩
  intro s hs l i j x
  let sI : Icc (0 : ℝ) T := ⟨s, hs.1.le, hs.2⟩
  have hdiff : ∀ j, Differentiable ℝ ((fun y => B s y j) ∘ torusProj) := fun j =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp
      (hB2 s hs)).differentiable (by norm_num)
  have hYf : (fun j => (Y j sI).1.2 x)
      = fun j => (((s ^ (1 + κ / 2) : ℝ) • P j s : torusC1Submodule (OneFormVal 𝔤))).1.2 x :=
    funext fun j => by rw [hY j sI hs.1]
  -- identification: `H = s^(1+κ/2) • (actual covariant Hessian)`
  have hid : H sI x j i l =
      (s ^ (1 + κ / 2) : ℝ) • covariantHessianOneForm S.bracket (B s) (J s).1.1 x j i l := by
    rw [hH, hU sI hs.1, hYf]
    exact weightedCovariantHessianEntry_eq_smul_covariantHessianOneForm S hs.1
      hdiff (J s) (P · s) (hP s hs) x j i l      -- `db`/`b` unfold definitionally
  -- uniform bound on the weighted Hessian entry
  have hHb : ‖H sI x j i l‖ ≤ max M₀ 0 := by
    have h1 := hM₀ (sI, x) (mem_univ _)
    have h2 : ‖H sI x j i l‖ ≤ ‖H sI x‖ :=
      (PiLp.norm_apply_le _ l).trans
        ((PiLp.norm_apply_le _ i).trans (PiLp.norm_apply_le _ j))
    exact (h2.trans h1).trans (le_max_left _ _)
  -- divide out the weight
  have hpos : 0 < s ^ (1 + κ / 2) := Real.rpow_pos_of_pos hs.1 _
  have hnorm : s ^ (1 + κ / 2) *
      ‖covariantHessianOneForm S.bracket (B s) (J s).1.1 x j i l‖ ≤ max M₀ 0 := by
    rw [← Real.norm_of_nonneg hpos.le, ← norm_smul, ← hid]; exact hHb
  have hexp : -((2 + κ) / 2) = -(1 + κ / 2) := by ring
  change ‖covariantHessianOneForm S.bracket (B s) (u s) x j i l‖ ≤ _
  rw [← hJ s hs, hexp, Real.rpow_neg hs.1.le, ← div_eq_mul_inv,
    le_div_iff₀ hpos]
  linarith [mul_comm (s ^ (1 + κ / 2)) ‖covariantHessianOneForm S.bracket (B s) (J s).1.1 x j i l‖]

/-- The same rough mild trajectory has the covariant second-jet estimate on its entire
positive slab. The estimate uses its weighted flat jet and the actual smooth background. -/
theorem exists_backgroundRoughMild_covariantSecondJet_bound
    (S : YMHSetting n 𝔤 V) {κ T T₀ : ℝ} (hκ : 0 < κ) (hκ' : κ < 1 / 2)
    (hT : 0 < T) (hT₀ : 0 < T₀) (hTT₀ : T ≤ T₀) (hT₁ : T₀ ≤ 1)
    {B : ℝ → Torus2 → OneFormVal 𝔤} (hB : IsYMFlowOn S (Icc 0 T₀) B)
    {u₀ : TestDual (OneFormVal 𝔤)} (hu₀ : u₀ ∈ negHolderSpace (-κ))
    (U : C(Icc (0 : ℝ) T, TorusJetFields (OneFormVal 𝔤)))
    (f : C(Icc (0 : ℝ) T, C(Torus2, OneFormVal 𝔤)))
    (J : Icc (0 : ℝ) T → torusC1Submodule (OneFormVal 𝔤))
    (hU₀ : U ⟨0, le_rfl, hT.le⟩ = 0)
    (hU : ∀ t, U t = roughJetWeight (κ / 2) t (J t))
    (P : Fin 2 → C(Ioc (0 : ℝ) T, torusC1Submodule (OneFormVal 𝔤)))
    (hP : ∀ i (s : Ioc (0 : ℝ) T), (P i s).1.1 =
      torusFirstJetPartialCLM i (J (projIcc 0 T hT.le s)))
    (hMild : ∀ (s : Ioc (0 : ℝ) T) x,
      let z : Icc (0 : ℝ) T := ⟨s, s.2.1.le, s.2.2⟩
      ((s : ℝ) ^ (-(κ + 1 / 2)) • f z) x =
        backgroundFlatForcing S (B s) (J z).1.1 x ∧
      (J z).1.1 x = heatFlow s u₀ x + (roughFlatJetDuhamel hT.le (κ + 1 / 2) f s).1.1 x) :
    let u (s : ℝ) := (J (projIcc 0 T hT.le s)).1.1
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Ioc 0 T, ∀ l i j x,
      ‖covD S.bracket (B s) l (covD S.bracket (B s) i (fun y => u s y j)) x‖ ≤
        M * s ^ (-((2 + κ) / 2)) := by
  intro u
  have hBT : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × (Fin 2 → ℝ) => B p.1 (torusProj p.2))
      (Icc (0 : ℝ) T ×ˢ univ) :=
    hB.1.mono (prod_mono_left (Icc_subset_Icc_right hTT₀))
  have hB2 (s : ℝ) (hs : s ∈ Ioc 0 T) : ContDiff ℝ 2 (B s ∘ torusProj) :=
    contDiff_torusLift_slice (hBT.of_le (by simp)) (Ioc_subset_Icc_self hs)
  have hdBc (k j : Fin 2) : Continuous (fun p : Icc (0 : ℝ) T × Torus2 =>
      torusPartial k (fun y => B p.1 y j) p.2) := by
    apply continuous_torusLift_slab (f := fun s => torusPartial k (fun y => B s y j))
    apply (contDiffOn_torusPartial hT (f := fun s y => B s y j) (m := 0) ?_ k).continuousOn
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) j).contDiff.comp_contDiffOn
      (hBT.of_le (by simp))
  obtain ⟨Y, hY₀, hY⟩ := exists_backgroundRoughMild_weightedSecondJet_zeroTrace
    S hκ hκ' hT hT₀ hTT₀ hT₁ hB hu₀ U f J hU₀ hU P hP hMild
  have hproj {s : ℝ} (hs : s ∈ Ioc 0 T) :
      projIcc 0 T hT.le s = ⟨s, hs.1.le, hs.2⟩ :=
    projIcc_of_mem hT.le (Ioc_subset_Icc_self hs)
  refine exists_secondJetNormBound_of_weightedCovariantHessianJets S hT.le
    hB2 (continuous_torusLift_slab hBT.continuousOn) hdBc U Y hY₀
    (fun s => J (projIcc 0 T hT.le s))
    (fun j s => if hs : s ∈ Ioc 0 T then P j ⟨s, hs⟩ else 0)
    (fun _ _ => rfl) (fun s hs j => ?_) (fun s hs => ?_) (fun j s hs => ?_)
  · rw [dif_pos hs]
    exact hP j ⟨s, hs⟩
  · rw [hproj ⟨hs, s.2.2⟩]
    exact hU s
  · have hmem : (s : ℝ) ∈ Ioc 0 T := ⟨hs, s.2.2⟩
    rw [dif_pos hmem]
    exact hY j ⟨s, hmem⟩

end WeightedCovariantHessianPath

end YangMillsGlobal

end
