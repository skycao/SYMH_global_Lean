/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.DeTurck.ParabolicRegularity
public import YangMillsGlobal.YMFlow.DeTurck.Persistence

/-! # Regularity of the differential polynomial in the DeTurck equation -/

public section

open Set

namespace YangMillsGlobal.Parabolic

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {T : ℝ} {hT : 0 ≤ T} {m : ℕ}

/-- Smooth dependence on space with values in time paths, together with joint regularity
through order m for each spatial derivative. -/
structure Field (hT : 0 ≤ T) (m : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  val : Plane → C(Icc 0 T, E)
  smooth : ContDiff ℝ (⊤ : ℕ∞) val
  regular : Regular hT m val

noncomputable def Field.map (u : Field hT m E) (L : E →L[ℝ] F) : Field hT m F where
  val x := L.compLeftContinuous ℝ _ (u.val x)
  smooth := (L.compLeftContinuous ℝ (Icc (0 : ℝ) T)).contDiff.comp u.smooth
  regular := u.regular.clm u.smooth L

noncomputable def Field.map₂ (u : Field hT m E) (v : Field hT m F) (B : E →L[ℝ] F →L[ℝ] G) :
    Field hT m G where
  val x := persistenceLiftBilinear B (u.val x) (v.val x)
  smooth := ((persistenceLiftBilinear (I := Icc (0 : ℝ) T) B).contDiff.comp
    u.smooth).clm_apply v.smooth
  regular := u.regular.bilinear v.regular u.smooth v.smooth B
    (persistenceLiftBilinear B) (persistenceLiftBilinear_apply B)

noncomputable def Field.add (u v : Field hT m E) : Field hT m E where
  val x := u.val x + v.val x
  smooth := u.smooth.add v.smooth
  regular := u.regular.add v.regular u.smooth v.smooth

noncomputable def Field.diff (u : Field hT m E) (j : Fin 2) : Field hT m E where
  val := spacePartial j u.val
  smooth := contDiff_partial u.smooth j
  regular := u.regular.spacePartial j

theorem Field.map_apply (u : Field hT m E) (L : E →L[ℝ] F) (x : Plane) (t : Icc 0 T) :
    (u.map L).val x t = L (u.val x t) := by unfold Field.map; rfl

theorem Field.map₂_apply (u : Field hT m E) (v : Field hT m F) (B : E →L[ℝ] F →L[ℝ] G)
    (x : Plane) (t : Icc 0 T) : (u.map₂ v B).val x t = B (u.val x t) (v.val x t) :=
  persistenceLiftBilinear_apply B _ _ t

theorem Field.add_apply (u v : Field hT m E) (x : Plane) (t : Icc 0 T) :
    (u.add v).val x t = u.val x t + v.val x t := by unfold Field.add; rfl

theorem Field.diff_apply (u : Field hT m E) (j : Fin 2) (x : Plane) (t : Icc 0 T) :
    (u.diff j).val x t = spacePartial j (fun y => u.val y t) x :=
  (congrFun (partial_clm (ContinuousMap.evalCLM ℝ (M := E) t)
    (u.smooth.differentiable (by simp)) j) x).symm

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private noncomputable def coordInject (i : Fin 2) : 𝔤 →L[ℝ] OneFormVal 𝔤 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin 2 => 𝔤) i)

private noncomputable def connectionTerm (S : YMHSetting n 𝔤 V) (u : Field hT m (OneFormVal 𝔤))
    (i j : Fin 2) : Field hT m 𝔤 :=
  let c (k : Fin 2) := u.map (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k)
  let b := S.bracket.toContinuousBilinearMap
  let p := (c j).map₂ ((c i).diff j) b
  let q := (c j).map₂ ((c j).diff i) b
  let r := (c j).map₂ ((c j).map₂ (c i) b) b
  (((p.add p).add (q.map (-ContinuousLinearMap.id ℝ 𝔤))).add r)

private noncomputable def expression (S : YMHSetting n 𝔤 V) (u : Field hT m (OneFormVal 𝔤)) :
    Field hT m (OneFormVal 𝔤) :=
  let component (i : Fin 2) :=
    ((connectionTerm S u i 0).add (connectionTerm S u i 1)).map (coordInject i)
  ((((u.diff 0).diff 0).add ((u.diff 1).diff 1)).add ((component 0).add (component 1)))

private theorem diff_eval_torus (u : Field hT m E) (A : Torus2 → E) (t : Icc 0 T)
    (ha : ∀ y, u.val y t = A (torusProj y)) (j : Fin 2) (x : Plane) :
    (u.diff j).val x t = torusPartial j A (torusProj x) := by
  have hc := (ContinuousMap.evalCLM ℝ (M := E) t).contDiff.comp u.smooth
  have he : (fun y => u.val y t) = A ∘ torusProj := funext ha
  have hs : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) := he ▸ hc
  rw [Field.diff_apply, he, torusPartial_torusProj (hs.differentiable (by simp) x)]
  rfl

private theorem connectionTerm_apply (S : YMHSetting n 𝔤 V) (u : Field hT m (OneFormVal 𝔤))
    (A : Torus2 → OneFormVal 𝔤) (t : Icc 0 T) (ha : ∀ y, u.val y t = A (torusProj y))
    (i j : Fin 2) (x : Plane) : (connectionTerm S u i j).val x t =
      (2:ℝ) • S.bracket (A (torusProj x) j) (torusPartial j (fun y => A y i) (torusProj x)) -
      S.bracket (A (torusProj x) j) (torusPartial i (fun y => A y j) (torusProj x)) +
      S.bracket (A (torusProj x) j) (S.bracket (A (torusProj x) j) (A (torusProj x) i)) := by
  let c (k : Fin 2) := u.map (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) k)
  have hc (k y) : (c k).val y t = A (torusProj y) k := by
    simp only [c, Field.map_apply, PiLp.proj_apply, ha]
  have hd (k l) : ((c k).diff l).val x t = torusPartial l (fun y => A y k) (torusProj x) :=
    diff_eval_torus (c k) _ t (hc k) l x
  simp only [connectionTerm, Field.add_apply, Field.map_apply, Field.map₂_apply,
    _root_.neg_apply, ContinuousLinearMap.id_apply]
  change _ + _ + -_ + _ = _
  simp only [c] at hc hd
  simp only [hd, PiLp.proj_apply, ha, LinearMap.toContinuousBilinearMap_apply,
    two_smul, sub_eq_add_neg]

private theorem expression_apply (S : YMHSetting n 𝔤 V) (u : Field hT m (OneFormVal 𝔤))
    (A : Torus2 → OneFormVal 𝔤) (t : Icc 0 T) (ha : ∀ y, u.val y t = A (torusProj y))
    (x : Plane) :
    (expression S u).val x t = flatLap A (torusProj x) + deturckNonlinear S A (torusProj x) := by
  have hd (j : Fin 2) (y : Plane) : (u.diff j).val y t = torusPartial j A (torusProj y) :=
    diff_eval_torus u A t ha j y
  have hdd (j : Fin 2) : ((u.diff j).diff j).val x t =
      torusPartial j (torusPartial j A) (torusProj x) := diff_eval_torus _ _ t (hd j) j x
  simp only [expression, Field.add_apply, Field.map_apply, hdd, flatLap, Fin.sum_univ_two]
  apply add_left_cancel_iff.mpr
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [coordInject, deturckNonlinear, Fin.sum_univ_two, PiLp.add_apply,
      connectionTerm_apply S u A t ha]

/-- A spatially smooth path satisfying the integrated DeTurck equation is jointly smooth
up to both endpoints. At each time order the equation expresses its next derivative through
a polynomial in spatial derivatives already controlled at that order. -/
theorem contDiffOn_of_deturck_velocity (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    (u v : Plane → C(Icc 0 T, OneFormVal 𝔤)) (A : Icc 0 T → Torus2 → OneFormVal 𝔤)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (ha : ∀ t y, u y t = A t (torusProj y))
    (heq : HasVelocity hT.le u v) (hv : ∀ t y, v y t =
      flatLap (A t) (torusProj y) + deturckNonlinear S (A t) (torusProj y)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (evalField hT.le u) (Icc 0 T ×ˢ univ) := by
  have allRegular : ∀ m : ℕ, Regular hT.le m u := by
    intro m
    induction m with
    | zero => exact regular_zero _ hu
    | succ m ih =>
      let U : Field hT.le m (OneFormVal 𝔤) := ⟨u, hu, ih⟩
      have he : (expression S U).val = v := by
        funext x
        ext t : 1
        exact (expression_apply S U (A t) t (ha t) x).trans (hv t x).symm
      exact regular_succ_of_velocity hT hu (he ▸ (expression S U).smooth)
        heq m ih (he ▸ (expression S U).regular)
  exact contDiffOn_infty.mpr fun m => (allRegular m).contDiffOn

theorem classical_of_spatially_smooth_path (S : YMHSetting n 𝔤 V) {T : ℝ} (hT : 0 < T)
    (u : Plane → C(Icc 0 T, OneFormVal 𝔤)) (A : Icc 0 T → Torus2 → OneFormVal 𝔤)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (ha : ∀ t y, u y t = A t (torusProj y))
    (hd : ∀ x t (ht : t ∈ Ioo 0 T), HasDerivAt (fun s => evalField hT.le u (s, x))
      (flatLap (A ⟨t, Ioo_subset_Icc_self ht⟩) (torusProj x) +
        deturckNonlinear S (A ⟨t, Ioo_subset_Icc_self ht⟩) (torusProj x)) t) :
    ContDiffOn ℝ (⊤ : ℕ∞) (evalField hT.le u) (Icc 0 T ×ˢ univ) := by
  let U : Field hT.le 0 (OneFormVal 𝔤) := ⟨u, hu, regular_zero hT.le hu⟩
  let V' := (expression S U).val
  have hv (t : Icc 0 T) (x : Plane) : V' x t =
      flatLap (A t) (torusProj x) + deturckNonlinear S (A t) (torusProj x) :=
    expression_apply S U (A t) t (ha t) x
  refine contDiffOn_of_deturck_velocity S hT u V' A hu ha
    (hasVelocity_of_hasDerivAt hT.le hu ?_) hv
  intro x t ht
  have ht' := Ioo_subset_Icc_self ht
  simpa only [evalField, projIcc_of_mem hT.le ht', hv] using hd x t ht

end YangMillsGlobal.Parabolic

end
