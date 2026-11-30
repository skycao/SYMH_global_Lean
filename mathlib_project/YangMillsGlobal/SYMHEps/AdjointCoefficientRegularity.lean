/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.SYMHEps.Uniqueness

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import YangMillsGlobal.Heat.PositiveTimeEvolution

/-! # Smooth coefficients of the coupled regularized SYMH difference -/

public section

open Set
open scoped ContDiff

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Evaluate the flux coefficient on the product carrier. -/
theorem symhDiffDivCoeff_apply (S : YMHSetting n 𝔤 V) (B : Torus2 → OneFormVal 𝔤)
    (j : Fin 2) (x : Torus2) (e : WithLp 2 (OneFormVal 𝔤 × V)) :
    symhDiffDivCoeff S B j x e =
      (-symhDiffSingleCLM (V := V) j)
        (∑ i : Fin 2, S.bracket (e.ofLp.1 i) (B x i)) := by
  unfold symhDiffDivCoeff symhDiffFluxLM
  rfl

/-- The flux coefficient `P_j` of the coupled difference is as smooth as the background `B`:
it depends linearly on `B(x)` and on no derivative of `B`. -/
theorem contDiffOn_symhDiffDivCoeff_lift (S : YMHSetting n 𝔤 V)
    {B : ℝ → Torus2 → OneFormVal 𝔤} {s : Set (ℝ × (Fin 2 → ℝ))} {N : ℕ∞ω}
    (hB : ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2)) s) (j : Fin 2) :
    ContDiffOn ℝ N
      (fun q : ℝ × (Fin 2 → ℝ) => symhDiffDivCoeff (V := V) S (B q.1) j (torusProj q.2)) s := by
  refine contDiffOn_clm_apply.mpr fun e => ?_
  simp only [symhDiffDivCoeff_apply]
  have h (i : Fin 2) : ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) =>
      S.bracket ((WithLp.ofLp e).1 i) (B q.1 (torusProj q.2) i)) s :=
    ((S.bracket.toContinuousBilinearMap ((WithLp.ofLp e).1 i)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i)).contDiff.comp_contDiffOn hB
  exact (-symhDiffSingleCLM (V := V) j).contDiff.comp_contDiffOn
    (ContDiffOn.sum fun i _ => h i)

/-- The drift coefficient `Q_m` of the coupled difference is as smooth as `(A', Φ')`:
it depends linearly on `(A'(x), Φ'(x))` and on no derivative of either field. -/
theorem contDiffOn_symhDiffDriftCoeff_lift (S : YMHSetting n 𝔤 V)
    {A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ' : ℝ → Torus2 → V}
    {s : Set (ℝ × (Fin 2 → ℝ))} {N : ℕ∞ω}
    (hA' : ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) => A' q.1 (torusProj q.2)) s)
    (hΦ' : ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) => Φ' q.1 (torusProj q.2)) s)
    (m : Fin 2) :
    ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) =>
      symhDiffDriftCoeff S (A' q.1) (Φ' q.1) m (torusProj q.2)) s := by
  refine contDiffOn_clm_apply.mpr fun e => ?_
  obtain ⟨c, z, rfl⟩ : ∃ (c : OneFormVal 𝔤) (z : V), e = WithLp.toLp 2 (c, z) :=
    ⟨_, _, rfl⟩
  simp only [symhDiffDriftCoeff_apply]
  have hA'i (i : Fin 2) :
      ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) => A' q.1 (torusProj q.2) i) s :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hA'
  have hbr (i : Fin 2) (a : 𝔤) : ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) =>
      S.bracket (A' q.1 (torusProj q.2) i) a) s :=
    (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn (hA'i i)).clm_apply
      contDiffOn_const
  let bilZ : V →L[ℝ] 𝔤 :=
    LinearMap.toContinuousLinearMap ((bil S).comp ((TensorProduct.mk ℝ V V).flip z))
  have hTr : ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) =>
      -(∑ i : Fin 2, S.bracket (A' q.1 (torusProj q.2) i) (c i)) +
        bil S (Φ' q.1 (torusProj q.2) ⊗ₜ[ℝ] z)) s :=
    (ContDiffOn.sum fun i _ => hbr i (c i)).neg.add (bilZ.contDiff.comp_contDiffOn hΦ')
  have hConn : ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) =>
      (fun l : Fin 2 => (2 : ℝ) • S.bracket (A' q.1 (torusProj q.2) m) (c l)) +
        Pi.single (M := fun _ : Fin 2 => 𝔤) m
          (-(∑ i : Fin 2, S.bracket (A' q.1 (torusProj q.2) i) (c i)) +
            bil S (Φ' q.1 (torusProj q.2) ⊗ₜ[ℝ] z))) s :=
    (contDiffOn_pi.mpr fun l => (hbr m (c l)).const_smul (2 : ℝ)).add
      ((LinearMap.toContinuousLinearMap
        (LinearMap.single ℝ (fun _ : Fin 2 => 𝔤) m)).contDiff.comp_contDiffOn hTr)
  have hHiggs : ContDiffOn ℝ N (fun q : ℝ × (Fin 2 → ℝ) =>
      (2 : ℝ) • S.ρStar (A' q.1 (torusProj q.2) m) z) s :=
    (((LinearMap.toContinuousLinearMap S.ρStar).contDiff.comp_contDiffOn
      (hA'i m)).clm_apply contDiffOn_const).const_smul (2 : ℝ)
  exact (LinearMap.toContinuousLinearMap
      (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap).contDiff.comp_contDiffOn
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff.comp_contDiffOn
      hConn).prodMk hHiggs)

section SymhZerothSmooth

open scoped ContDiff

variable {s : Set (ℝ × (Fin 2 → ℝ))} {N : ℕ∞ω}

private theorem contDiffOn_symhBracket (S : YMHSetting n 𝔤 V) {f g : ℝ × (Fin 2 → ℝ) → 𝔤}
    (hf : ContDiffOn ℝ N f s) (hg : ContDiffOn ℝ N g s) :
    ContDiffOn ℝ N (fun q => S.bracket (f q) (g q)) s :=
  (S.bracket.toContinuousBilinearMap.contDiff.comp_contDiffOn hf).clm_apply hg

private theorem contDiffOn_symhRhoStar (S : YMHSetting n 𝔤 V) {f : ℝ × (Fin 2 → ℝ) → 𝔤}
    {g : ℝ × (Fin 2 → ℝ) → V} (hf : ContDiffOn ℝ N f s) (hg : ContDiffOn ℝ N g s) :
    ContDiffOn ℝ N (fun q => S.ρStar (f q) (g q)) s :=
  ((LinearMap.toContinuousLinearMap S.ρStar).contDiff.comp_contDiffOn hf).clm_apply hg

private theorem contDiffOn_symhBilTmul (S : YMHSetting n 𝔤 V) {f g : ℝ × (Fin 2 → ℝ) → V}
    (hf : ContDiffOn ℝ N f s) (hg : ContDiffOn ℝ N g s) :
    ContDiffOn ℝ N (fun q => bil S (f q ⊗ₜ[ℝ] g q)) s :=
  (((TensorProduct.mk ℝ V V).compr₂ (bil S)).toContinuousBilinearMap.contDiff.comp_contDiffOn
    hf).clm_apply hg

omit [FiniteDimensional ℝ 𝔤] in
private theorem contDiffOn_oneFormProj {A : ℝ × (Fin 2 → ℝ) → OneFormVal 𝔤}
    (hA : ContDiffOn ℝ N A s) (i : Fin 2) : ContDiffOn ℝ N (fun q => A q i) s :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => 𝔤) i).contDiff.comp_contDiffOn hA

variable {a b : ℝ} {m : ℕ∞ω}

/-- The DeTurck zeroth-order component at a fixed vector is jointly `C^m`. -/
theorem contDiffOn_deturckDiffZerothComp_apply (S : YMHSetting n 𝔤 V) (hab : a < b)
    {A A' : ℝ → Torus2 → OneFormVal 𝔤}
    (hA : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hA' : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => A' q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (i : Fin 2) (c : OneFormVal 𝔤) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      deturckDiffZerothComp S (A q.1) (A' q.1) i (torusProj q.2) c)
      (Set.Icc a b ×ˢ Set.univ) := by
  have hA₀ := hA.of_le le_self_add
  have hd (j k : Fin 2) : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      torusPartial j (fun y => A q.1 y k) (torusProj q.2)) (Set.Icc a b ×ˢ Set.univ) :=
    contDiffOn_torusPartial_lift (f := fun r y => A r y k) hab (contDiffOn_oneFormProj hA k) j
  have hc (k : Fin 2) : ContDiffOn ℝ m (fun _ : ℝ × (Fin 2 → ℝ) => c k)
      (Set.Icc a b ×ˢ Set.univ) := contDiffOn_const
  simp only [deturckDiffZerothComp, LinearMap.coe_mk, AddHom.coe_mk]
  refine ContDiffOn.sum fun j _ => ?_
  exact (((((contDiffOn_symhBracket S (hc j) (hd j i)).const_smul (2 : ℝ)).sub
    (contDiffOn_symhBracket S (hc j) (hd i j))).add
    (contDiffOn_symhBracket S (hc j) (contDiffOn_symhBracket S
      (contDiffOn_oneFormProj hA₀ j) (contDiffOn_oneFormProj hA₀ i)))).add
    (contDiffOn_symhBracket S (contDiffOn_oneFormProj hA' j)
      (contDiffOn_symhBracket S (hc j) (contDiffOn_oneFormProj hA₀ i)))).add
    (contDiffOn_symhBracket S (contDiffOn_oneFormProj hA' j)
      (contDiffOn_symhBracket S (contDiffOn_oneFormProj hA' j) (hc i)))

/-- The Higgs-current zeroth-order component at a fixed vector is jointly `C^m`. -/
theorem contDiffOn_symhCurrentDiffZeroth_apply (S : YMHSetting n 𝔤 V) (hab : a < b)
    {A A' : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hA' : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => A' q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hΦ : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => Φ q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hΦ' : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => Φ' q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (k : Fin 2) (c : OneFormVal 𝔤) (w : V) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      symhCurrentDiffZeroth S (A q.1) (A' q.1) (Φ q.1) (Φ' q.1) k (torusProj q.2) (c, w))
      (Set.Icc a b ×ˢ Set.univ) := by
  have hΦ₀ := hΦ.of_le le_self_add
  have hd : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      torusPartial k (Φ q.1) (torusProj q.2)) (Set.Icc a b ×ˢ Set.univ) :=
    contDiffOn_torusPartial_lift (f := Φ) hab hΦ k
  have hc : ContDiffOn ℝ m (fun _ : ℝ × (Fin 2 → ℝ) => c k)
      (Set.Icc a b ×ˢ Set.univ) := contDiffOn_const
  have hw : ContDiffOn ℝ m (fun _ : ℝ × (Fin 2 → ℝ) => w)
      (Set.Icc a b ×ˢ Set.univ) := contDiffOn_const
  simp only [symhCurrentDiffZeroth_apply, symhCurrentDiffConnCoeff, symhCurrentDiffHiggsCoeff,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact (contDiffOn_symhBilTmul S hΦ' (contDiffOn_symhRhoStar S hc hΦ₀)).add
    ((contDiffOn_symhBilTmul S hw
        (hd.add (contDiffOn_symhRhoStar S (contDiffOn_oneFormProj hA k) hΦ₀))).add
      (contDiffOn_symhBilTmul S hΦ'
        (contDiffOn_symhRhoStar S (contDiffOn_oneFormProj hA' k) hw)))

/-- The Higgs zeroth-order operator at a fixed vector is jointly `C^m`. -/
theorem contDiffOn_symhHiggsDiffZeroth_apply (S : YMHSetting n 𝔤 V) (CΦ : V →ₗ[ℝ] V)
    (hab : a < b) {A A' B : ℝ → Torus2 → OneFormVal 𝔤} {Φ Φ' : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hA' : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => A' q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hB : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hΦ : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => Φ q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hΦ' : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => Φ' q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (c : OneFormVal 𝔤) (w : V) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      symhHiggsDiffZeroth S CΦ (A q.1) (A' q.1) (B q.1) (Φ q.1) (Φ' q.1) (torusProj q.2) (c, w))
      (Set.Icc a b ×ˢ Set.univ) := by
  have hΦ₀ := hΦ.of_le le_self_add
  have hB₀ := hB.of_le le_self_add
  have hdΦ (j : Fin 2) : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      torusPartial j (Φ q.1) (torusProj q.2)) (Set.Icc a b ×ˢ Set.univ) :=
    contDiffOn_torusPartial_lift (f := Φ) hab hΦ j
  have hdiv : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => divFlat (B q.1) (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ) := by
    simp only [divFlat]
    exact ContDiffOn.sum fun j _ => contDiffOn_torusPartial_lift (f := fun r y => B r y j) hab
      (contDiffOn_oneFormProj hB j) j
  have hc (k : Fin 2) : ContDiffOn ℝ m (fun _ : ℝ × (Fin 2 → ℝ) => c k)
      (Set.Icc a b ×ˢ Set.univ) := contDiffOn_const
  have hw : ContDiffOn ℝ m (fun _ : ℝ × (Fin 2 → ℝ) => w)
      (Set.Icc a b ×ˢ Set.univ) := contDiffOn_const
  have hcub : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      cubicDiffCLM (Φ q.1 (torusProj q.2)) (Φ' q.1 (torusProj q.2)) w)
      (Set.Icc a b ×ˢ Set.univ) := by
    simp only [cubicDiffCLM_apply]
    exact ((hΦ₀.norm_sq ℝ).smul hw).add (((hΦ₀.add hΦ').inner ℝ hw).smul hΦ')
  simp only [symhHiggsDiffZeroth_apply, symhHiggsDiffConnCoeff, symhHiggsDiffHiggsCoeff,
    LinearMap.coe_mk, AddHom.coe_mk, add_apply,
    sub_apply, sum_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  refine (ContDiffOn.sum fun j _ => ?_).add ?_
  · exact ((((contDiffOn_symhRhoStar S (hc j) (hdΦ j)).const_smul (2 : ℝ)).add
      (contDiffOn_symhRhoStar S (hc j)
        (contDiffOn_symhRhoStar S (contDiffOn_oneFormProj hA j) hΦ₀))).add
      (contDiffOn_symhRhoStar S (contDiffOn_oneFormProj hA' j)
        (contDiffOn_symhRhoStar S (hc j) hΦ₀))).add
      (contDiffOn_symhRhoStar S
        (contDiffOn_symhBracket S (hc j) (contDiffOn_oneFormProj hB₀ j)) hΦ₀)
  · exact (((ContDiffOn.sum fun j _ => contDiffOn_symhRhoStar S (contDiffOn_oneFormProj hA' j)
        (contDiffOn_symhRhoStar S (contDiffOn_oneFormProj hA' j) hw)).add
      (contDiffOn_symhRhoStar S (hdiv.add (ContDiffOn.sum fun j _ =>
        contDiffOn_symhBracket S (contDiffOn_oneFormProj hA' j)
          (contDiffOn_oneFormProj hB₀ j))) hw)).sub hcub).add contDiffOn_const

/-- Joint `C^m` smoothness, in operator norm, of the zeroth-order coefficient `R` of the coupled
regularized difference on `[a, b] × ℝ²`, from `A, B, Φ ∈ C^(m+1)` and `A', Φ' ∈ C^m`. -/
theorem contDiffOn_symhDiffZerothCoeff_lift (S : YMHSetting n 𝔤 V) (CA : 𝔤 →ₗ[ℝ] 𝔤)
    (CΦ : V →ₗ[ℝ] V) (hab : a < b) {A A' B : ℝ → Torus2 → OneFormVal 𝔤}
    {Φ Φ' : ℝ → Torus2 → V}
    (hA : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => A q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hA' : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => A' q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hB : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => B q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hΦ : ContDiffOn ℝ (m + 1) (fun q : ℝ × (Fin 2 → ℝ) => Φ q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ))
    (hΦ' : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => Φ' q.1 (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ)) :
    ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      symhDiffZerothCoeff S CA CΦ (A q.1) (A' q.1) (B q.1) (Φ q.1) (Φ' q.1) (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ) := by
  refine contDiffOn_clm_apply.mpr fun e => ?_
  obtain ⟨c, w, rfl⟩ : ∃ (c : OneFormVal 𝔤) (w : V), e = WithLp.toLp 2 (c, w) :=
    ⟨_, _, rfl⟩
  simp only [symhDiffZerothCoeff_apply]
  have hA₀ := hA.of_le le_self_add
  have hB₀ := hB.of_le le_self_add
  have hdiv : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) => divFlat (B q.1) (torusProj q.2))
      (Set.Icc a b ×ˢ Set.univ) := by
    simp only [divFlat]
    exact ContDiffOn.sum fun j _ => contDiffOn_torusPartial_lift (f := fun r y => B r y j) hab
      (contDiffOn_oneFormProj hB j) j
  have hc (k : Fin 2) : ContDiffOn ℝ m (fun _ : ℝ × (Fin 2 → ℝ) => c k)
      (Set.Icc a b ×ˢ Set.univ) := contDiffOn_const
  have hConn (k : Fin 2) : ContDiffOn ℝ m (fun q : ℝ × (Fin 2 → ℝ) =>
      symhConnDiffZerothComp S CA (A q.1) (A' q.1) (B q.1) (Φ q.1) (Φ' q.1) k
        (torusProj q.2) (c, w)) (Set.Icc a b ×ˢ Set.univ) := by
    simp only [symhConnDiffZerothComp, LinearMap.coe_mk, AddHom.coe_mk]
    exact (((contDiffOn_deturckDiffZerothComp_apply S hab hA hA' k c).sub
      ((contDiffOn_symhBracket S (hc k) (hdiv.add (ContDiffOn.sum fun j _ =>
          contDiffOn_symhBracket S (contDiffOn_oneFormProj hA₀ j)
            (contDiffOn_oneFormProj hB₀ j)))).add
        (contDiffOn_symhBracket S (contDiffOn_oneFormProj hA' k) (ContDiffOn.sum fun j _ =>
          contDiffOn_symhBracket S (hc j) (contDiffOn_oneFormProj hB₀ j))))).add
      (contDiffOn_symhCurrentDiffZeroth_apply S hab hA₀ hA' hΦ hΦ' k c w)).add
      contDiffOn_const
  exact (LinearMap.toContinuousLinearMap
      (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).symm.toLinearMap).contDiff.comp_contDiffOn
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => 𝔤)).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr hConn)).prodMk
      (contDiffOn_symhHiggsDiffZeroth_apply S CΦ hab hA₀ hA' hB hΦ hΦ' c w))

end SymhZerothSmooth

end YangMillsGlobal

end
