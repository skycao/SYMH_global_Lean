/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.YMFlow.FlatHeat.TorusJet

/-! # Translation of continuous fields and first jets on the torus -/

public section

namespace YangMillsGlobal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[expose] noncomputable def torusTranslate (a : Torus2) : C(Torus2,E) →L[ℝ] C(Torus2,E) :=
  ContinuousMap.compCLM ℝ E ⟨fun x => x + a, continuous_id.add continuous_const⟩

theorem torusTranslate_apply (a : Torus2) (f : C(Torus2, E)) (x : Torus2) :
    torusTranslate a f x = f (x+a) := rfl

theorem norm_torusTranslate_le (a : Torus2) (f : C(Torus2, E)) : ‖torusTranslate a f‖ ≤ ‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => f.norm_coe_le_norm (x+a)

private theorem hasFDerivAt_torusTranslate (a : Torus2) (f : torusC1Submodule E) (x : Fin 2 → ℝ) :
    HasFDerivAt (torusTranslate a f.1.1 ∘ torusProj) (torusTranslate a f.1.2 (torusProj x)) x := by
  obtain ⟨v, rfl⟩ := torusProj_surjective a
  have hproj (w : Fin 2 → ℝ) : torusProj (w+v) = torusProj w + torusProj v := rfl
  have hf : HasFDerivAt (f.1.1 ∘ torusProj) (f.1.2 (torusProj (x+v))) (x+v) := f.2 _
  simpa only [Function.comp_def, id_eq, hproj, torusTranslate_apply, ContinuousLinearMap.comp_id]
    using hf.comp x ((hasFDerivAt_id x).add_const v)

noncomputable def torusTranslateJet (a : Torus2) :
    torusC1Submodule E →L[ℝ] torusC1Submodule E :=
  (((torusTranslate a).prodMap (torusTranslate a)).comp (torusC1Submodule E).subtypeL).codRestrict
    _ (hasFDerivAt_torusTranslate a)

theorem torusTranslateJet_value (a : Torus2) (f : torusC1Submodule E) :
    (torusTranslateJet a f).1.1 = torusTranslate a f.1.1 := by unfold torusTranslateJet; rfl

theorem torusTranslateJet_deriv (a : Torus2) (f : torusC1Submodule E) :
    (torusTranslateJet a f).1.2 = torusTranslate a f.1.2 := by unfold torusTranslateJet; rfl

theorem norm_torusTranslateJet_le (a : Torus2) (f : torusC1Submodule E) :
    ‖torusTranslateJet a f‖ ≤ ‖f‖ := by
  change max ‖(torusTranslateJet a f).1.1‖ ‖(torusTranslateJet a f).1.2‖ ≤ max ‖f.1.1‖ ‖f.1.2‖
  rw [torusTranslateJet_value, torusTranslateJet_deriv]
  exact max_le_max (norm_torusTranslate_le ..) (norm_torusTranslate_le ..)

theorem torusPartial_translate (f : Torus2 → E) (a x : Torus2) (j : Fin 2) :
    torusPartial j (fun y => f (y+a)) x = torusPartial j f (x+a) := by
  unfold torusPartial
  simp only [add_right_comm x _ a]

end YangMillsGlobal

end
