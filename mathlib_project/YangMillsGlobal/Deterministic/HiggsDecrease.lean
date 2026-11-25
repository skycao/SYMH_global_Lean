module

public import YangMillsGlobal.Deterministic.System
public import YangMillsGlobal.Frozen.Initial.IsSmoothYMFlowFrom
public import YangMillsGlobal.Frozen.Params.KappaOf
public import YangMillsGlobal.Frozen.Params.ROf
public import YangMillsGlobal.Frozen.SmoothData.CovEnergy

import Mathlib.Analysis.Real.Pi.Bounds
import YangMillsGlobal.Deterministic.HiggsEvolution
import YangMillsGlobal.Deterministic.LargeHiggsTraceEstimates
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.SmoothData.EnergyIdentity
import YangMillsGlobal.YMFlow.TorusCalculus

/-! # Deterministic Higgs norm drops and energy decrease

Internal proofs for §5 of `Yang-Mills_Global.tex` (L6763–6775 and L7267–7287).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (S3). The squared L² space-time norm of |h| |∇_{B+C}h| at L6773 and L7271. -/
noncomputable def higgsFourDissipation (S : YMHSetting n 𝔤 V) (t : ℝ)
    (A : ℝ → Torus2 → OneFormVal 𝔤) (h : ℝ → Torus2 → V) : ℝ :=
  ∫ s in Ioc 0 t, ∫ x : Torus2, ‖h s x‖ ^ 2 *
    (∑ j : Fin 2, ‖covD (higgsAct S) (A s) j (h s) x‖ ^ 2)

/-- Internal (S3). The decrease in L7267–7272. The two unnormalized Lᵖ coefficients come from L6768.
The argument `Bplus` is the smooth reference flow, and `A` is the actual B+C. -/
noncomputable def deterministicDecrease (S : YMHSetting n 𝔤 V)
    (r γ₁ c₄ cᵣ t : ℝ) (Bplus A : ℝ → Torus2 → OneFormVal 𝔤)
    (h₀ : Torus2 → V) (h : ℝ → Torus2 → V) : ℝ :=
  let R := (eLpNorm h₀ (ENNReal.ofReal r) volume).toReal
  let Q := (eLpNorm h₀ 4 volume).toReal
  2 * (∫ s in Ioc 0 t, ∫ x : Torus2, ‖covDivCurvature S (Bplus s) x‖ ^ 2) +
    (if 1 ≤ R then cᵣ * R ^ (3 + 2 : ℝ) * t else 0) +
    (if 1 ≤ Q then
      max (γ₁ * ((eLpNorm (h t) 4 volume).toReal) ^ (γ₁ - 4) *
        higgsFourDissipation S t A h) (c₄ * Q ^ (γ₁ + 2) * t) else 0)

end YangMillsGlobal

end

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem higgsDecrease_time_lp_budget (S : YMHSetting n 𝔤 V)
    {C₀ κ r T p : ℝ} (hC₀ : 0 ≤ C₀) (hT : 0 < T) (hT₁ : T ≤ 1)
    (hp : 2 ≤ p) (hpr : p ≤ r) {B : ℝ → Torus2 → OneFormVal 𝔤} {h₀ : Torus2 → V}
    {Hrough₀ : TestDual V} (hMem : MemLp h₀ (ENNReal.ofReal r) volume)
    (hsmall : deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal 1) :
    T * (eLpNorm h₀ (ENNReal.ofReal p) volume).toReal ^ 2 ≤ (2 * Real.pi) ^ 2 := by
  let N (q : ℝ) := (eLpNorm h₀ (ENNReal.ofReal q) volume).toReal
  let Λ := (2 * Real.pi) ^ 2
  have hΛ : 1 ≤ Λ := by dsimp [Λ]; nlinarith [Real.pi_gt_three]
  have hp₀ : 0 < p := by linarith
  have hr₀ := hp₀.trans_le hpr
  have hLoss : 1 ≤ gronwallPertLoss S C₀ T B 10 :=
    (one_le_gronwallFactor hC₀ (fun s => curvature S (B s)) 0 T).trans
      (gronwallFactor_le_gronwallPertLoss S C₀ T B 10)
  have hweighted : ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) *
      eLpNorm h₀ (ENNReal.ofReal r) volume ≤ 1 := by
    rw [ENNReal.ofReal_one] at hsmall
    exact (le_self_add.trans (le_mul_of_one_le_left zero_le hLoss)).trans hsmall
  have hsmallR := ENNReal.toReal_mono ENNReal.one_ne_top hweighted
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le _),
    ENNReal.toReal_one] at hsmallR
  have hfactor : T = T ^ (2 / r) * (T ^ (1 / 2 - 1 / r)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hT.le, ← Real.rpow_add hT]
    rw [show 2 / r + (1 / 2 - 1 / r) * (2 : ℕ) = 1 by push_cast; ring, Real.rpow_one]
  have htime : T * N r ^ 2 ≤ 1 := by
    have hsquare : (T ^ (1 / 2 - 1 / r) * N r) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (by positivity) hsmallR 2
    have htimepow : T ^ (2 / r) ≤ 1 := Real.rpow_le_one hT.le hT₁ (by positivity)
    calc
      _ = T ^ (2 / r) * (T ^ (1 / 2 - 1 / r) * N r) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← hfactor]
      _ ≤ T ^ (2 / r) * 1 := mul_le_mul_of_nonneg_left hsquare (by positivity)
      _ ≤ 1 := by simpa only [mul_one] using htimepow
  let α := 1 / p - 1 / r
  have hLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hpr)
    hMem.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp₀.le, ENNReal.toReal_ofReal hr₀.le, torus_volume_univ,
    ENNReal.ofReal_rpow_of_pos (zero_lt_one.trans_le hΛ)] at hLp
  have hLpR : N p ≤ N r * Λ ^ α := by
    have hle := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hMem.eLpNorm_ne_top ENNReal.ofReal_ne_top) hLp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)] at hle
  have hα₁ : α * (2 : ℕ) ≤ 1 := by
    have hpInv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp
    dsimp only [α]
    linarith [one_div_nonneg.mpr hr₀.le]
  change T * N p ^ 2 ≤ Λ
  calc
    _ ≤ T * (N r * Λ ^ α) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hLpR 2) hT.le
    _ = (T * N r ^ 2) * Λ ^ (α * (2 : ℕ)) := by
      rw [mul_pow, ← mul_assoc, Real.rpow_mul_natCast (by positivity)]
    _ ≤ Λ := by
      simpa only [one_mul, Real.rpow_one] using
        mul_le_mul htime (Real.rpow_le_rpow_of_exponent_le hΛ hα₁)
          (Real.rpow_nonneg (by positivity) _) zero_le_one

private theorem higgsDecrease_curvature_drop (S : YMHSetting n 𝔤 V)
    {A : Torus2 → OneFormVal 𝔤} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsSmoothYMFlowFrom S A B) {t : ℝ} (ht : 0 ≤ t) :
    let E (A : Torus2 → OneFormVal 𝔤) :=
      eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2
    E A ≠ ⊤ ∧ E (B t) ≠ ⊤ ∧
      2 * (∫ s in Ioc 0 t, ∫ x : Torus2, ‖covDivCurvature S (B s) x‖ ^ 2) =
        (E A).toReal - (E (B t)).toReal := by
  intro E
  have hBt : IsYMFlowOn S (Icc 0 (t + 1)) B :=
    ⟨hB.1.1.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
      fun s hs => hB.1.2 s (interior_mono Icc_subset_Ici_self hs)⟩
  obtain ⟨hCurv, hDiss⟩ := hBt.continuous_energy_densities S (by linarith)
  have hSlice {f : ℝ → Torus2 → ℝ}
      (hf : Continuous (fun q : Icc (0 : ℝ) (t + 1) × Torus2 => f q.1 q.2))
      {s : ℝ} (hs : s ∈ Icc 0 (t + 1)) : Continuous (f s) :=
    hf.comp ((continuous_const (y := (⟨s, hs⟩ : Icc (0 : ℝ) (t + 1)))).prodMk continuous_id)
  have hFin (s : ℝ) (hs : s ∈ Icc 0 (t + 1)) : E (B s) ≠ ⊤ := by
    dsimp only [E]
    rw [eLpNorm_twoFormNorm_curvature_sq S
      (hSlice (f := fun s x => ‖curvature S (B s) x 0 1‖ ^ 2) hCurv hs)]
    exact ENNReal.ofReal_ne_top
  have hE₀ : E A ≠ ⊤ := hB.2 ▸ hFin 0 ⟨le_rfl, by linarith⟩
  have hEt : E (B t) ≠ ⊤ := hFin t ⟨ht, by linarith⟩
  let d (s : ℝ) := ∫ x : Torus2, ‖covDivCurvature S (B s) x‖ ^ 2
  have hd₀ (s : ℝ) : 0 ≤ d s := integral_nonneg fun _ => sq_nonneg _
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 (t + 1) := fun _ hs => ⟨hs.1, by linarith [hs.2]⟩
  have hd : IntegrableOn d (Icc 0 t) volume :=
    ((continuousOn_torus_integral hDiss).mono hsub).integrableOn_compact isCompact_Icc
  have hI : ∫⁻ s in Icc (0 : ℝ) t, ∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2 =
      ENNReal.ofReal (∫ s in Ioc 0 t, d s) := by
    calc
      _ = ∫⁻ s in Icc (0 : ℝ) t, ENNReal.ofReal (d s) := by
        apply setLIntegral_congr_fun measurableSet_Icc
        intro s hs
        change (∫⁻ x, ‖covDivCurvature S (B s) x‖ₑ ^ 2) = ENNReal.ofReal (d s)
        unfold d
        rw [ofReal_integral_eq_lintegral_ofReal
          (integrable_torus_of_continuous
            (hSlice (f := fun s x => ‖covDivCurvature S (B s) x‖ ^ 2) hDiss (hsub hs)))
          (ae_of_all _ fun _ => sq_nonneg _)]
        congr 1
        funext x
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ = _ := by
        rw [← integral_Icc_eq_integral_Ioc,
          ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ hd₀)]
  have hId := hB.energy_identity S ht
  change E (B t) + 2 * _ = E A at hId
  rw [hI] at hId
  have hR := congrArg ENNReal.toReal hId
  rw [ENNReal.toReal_add hEt (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      fun s _ => hd₀ s)] at hR
  norm_num at hR
  exact ⟨hE₀, hEt, eq_sub_of_add_eq (add_comm _ _ |>.trans hR)⟩

private theorem higgsDecrease_covEnergy_toReal (S : YMHSetting n 𝔤 V)
    {r γ : ℝ} (hγ : 0 ≤ γ) {A : Torus2 → OneFormVal 𝔤} {f : Torus2 → V}
    (hE : eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2 ≠ ⊤)
    (h₄ : MemLp f 4 volume) (hr : MemLp f (ENNReal.ofReal r) volume) :
    (covEnergy S r γ 3 A f).toReal =
      (eLpNorm (fun x => twoFormNorm (curvature S A x)) 2 volume ^ 2).toReal +
        (eLpNorm f 4 volume).toReal ^ γ + (eLpNorm f (ENNReal.ofReal r) volume).toReal ^ (3 : ℝ) +
        10 := by
  have h₄fin := ENNReal.rpow_ne_top_of_nonneg hγ h₄.eLpNorm_ne_top
  have hrfin := ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) hr.eLpNorm_ne_top
  have hsum := ENNReal.add_ne_top.mpr ⟨hE, h₄fin⟩
  rw [covEnergy, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hsum, hrfin⟩) (by norm_num),
    ENNReal.toReal_add hsum hrfin, ENNReal.toReal_add hE h₄fin, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow]
  norm_num

/-- Internal (S3).
OPTION for Q4 (recommended), NOT in the default packet: [S3] with `∃ c` before
`∀ᶠ C₀`, so that c = c(γ, p) is uniform in C₀ and ϰ (TeX "≳_γ", L6768; C_{γ₂,r} at L7271).
Positivity is then stated for all p ≥ 2. Everything else is the default text. -/
theorem largeHiggs_drops_and_deterministicDecrease_le_uniform_internal (S : YMHSetting n 𝔤 V) :
    ∃ c : ℝ → ℝ → ℝ, (∀ γ p : ℝ, 0 < γ → 2 ≤ p → 0 < c γ p) ∧
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1,
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
          {H h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
          IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsLargeHiggs S r T B C h₀ h → h 0 = h₀ →
          deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ →
          let N := fun (p t : ℝ) => (eLpNorm (h t) (ENNReal.ofReal p) volume).toReal
          (∀ γ p : ℝ, 0 < γ → 2 ≤ p → p ≤ r → 1 ≤ N r 0 →
            ∀ t ∈ Icc 0 T, c γ p * N p 0 ^ (γ + 2) * t ≤ N p 0 ^ γ - N p t ^ γ) ∧
          (IntegrableOn (fun s => ∫ x : Torus2, ‖h s x‖ ^ 2 *
              (∑ j : Fin 2, ‖covD (higgsAct S) ((B + C) s) j (h s) x‖ ^ 2)) (Ioc 0 T) ∧
            ∀ γ : ℝ, 4 ≤ γ → ∀ t ∈ Icc 0 T,
              γ * N 4 t ^ (γ - 4) * higgsFourDissipation S t (B + C) h ≤
                N 4 0 ^ γ - N 4 t ^ γ) ∧
          (∀ γ₁ : ℝ, 4 ≤ γ₁ →
            ∀ {Aplus : Torus2 → OneFormVal 𝔤} {Bplus : ℝ → Torus2 → OneFormVal 𝔤},
            IsSmoothYMFlowFrom S Aplus Bplus → ∀ t ∈ Icc 0 T,
              let D := deterministicDecrease S r γ₁ (c γ₁ 4) (c 3 r) t Bplus (B + C) h₀ h
              0 ≤ D ∧ D ≤ (covEnergy S r γ₁ 3 Aplus h₀).toReal -
                (covEnergy S r γ₁ 3 (Bplus t) (h t)).toReal) := by
  classical
  have hΛ : 0 < (2 * Real.pi) ^ 2 := by positivity
  let F (γ p : ℝ) (hγ : 0 < γ) (hp : 2 ≤ p) :=
    exists_largeHiggs_normDrops_of_lp_trace S hp hΛ hγ
  let c (γ p : ℝ) : ℝ :=
    if h : 0 < γ ∧ 2 ≤ p then Classical.choose (F γ p h.1 h.2) else 1
  have hc (γ p : ℝ) (hγ : 0 < γ) (hp : 2 ≤ p) : 0 < c γ p := by
    simpa only [c, dite_eq_left (And.intro hγ hp)] using (Classical.choose_spec (F γ p hγ hp)).1
  refine ⟨c, hc, ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with C₀ hC₀
  have hnear : ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ), ϰ < 1 / 4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hnear] with ϰ hϰ hϰ₁
  have hϰ₀ : 0 < ϰ := hϰ
  let r := rOf ϰ
  have hr : 4 ≤ r := by
    change 4 ≤ rOf ϰ
    rw [rOf, show (-128 : ℤ) = -(128 : ℤ) by rfl, zpow_neg]
    change 4 ≤ (ϰ ^ (128 : ℕ))⁻¹
    have hpow : ϰ ^ (128 : ℕ) ≤ 1 / 4 := calc
      _ = ϰ ^ (127 : ℕ) * ϰ := pow_succ _ _
      _ ≤ 1 * ϰ := mul_le_mul_of_nonneg_right (pow_le_one₀ hϰ₀.le (by linarith)) hϰ₀.le
      _ ≤ _ := by simpa only [one_mul] using hϰ₁.le
    simpa using one_div_le_one_div_of_le (pow_pos hϰ₀ 128) hpow
  dsimp only
  refine ⟨1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
  intro T hT hT₁ B₀ B C H h H₀ Hrough₀ h₀ hB hC _ hh hzero hsmall
  let N (p t : ℝ) := (eLpNorm (h t) (ENNReal.ofReal p) volume).toReal
  let diss (s : ℝ) := ∫ x : Torus2, ‖h s x‖ ^ 2 *
    (∑ j : Fin 2, ‖covD (higgsAct S) ((B + C) s) j (h s) x‖ ^ 2)
  have hBC (A : ℝ → Torus2 → OneFormVal 𝔤) (hA : A ∈ ({B, C} : Set _)) :
      ContDiffOn ℝ (⊤ : ℕ∞)
        (fun z : ℝ × (Fin 2 → ℝ) => A z.1 (torusProj z.2)) (Ioc 0 T ×ˢ univ) := by
    rcases mem_insert_iff.mp hA with rfl | hA
    · exact hB.1.2.1.1
    · obtain rfl := mem_singleton_iff.mp hA
      exact hC.2.1.1
  have hBudget (p : ℝ) (hp : 2 ≤ p) (hpr : p ≤ r) : T * N p 0 ^ 2 ≤ (2 * Real.pi) ^ 2 := by
    dsimp only [N]
    rw [hzero]
    exact higgsDecrease_time_lp_budget S hC₀ hT hT₁ hp hpr hh.2.1 hsmall
  have hDrop (γ p : ℝ) (hγ : 0 < γ) (hp : 2 ≤ p) (hpr : p ≤ r) :
      ∀ t ∈ Icc 0 T, c γ p * N p 0 ^ (γ + 2) * t ≤ N p 0 ^ γ - N p t ^ γ := by
    have h := (Classical.choose_spec (F γ p hγ hp)).2 (max_le hpr hr) hT hBC hh hzero
      (hBudget p hp hpr)
    simpa only [c, dite_eq_left (And.intro hγ hp), N] using h.1
  have hDiss (γ : ℝ) (hγ : 4 ≤ γ) : IntegrableOn diss (Ioc 0 T) ∧
      ∀ t ∈ Icc 0 T, γ * N 4 t ^ (γ - 4) * higgsFourDissipation S t (B + C) h ≤
        N 4 0 ^ γ - N 4 t ^ γ := by
    have hp : (2 : ℝ) ≤ 4 := by norm_num
    have hγ₀ : 0 < γ := by linarith
    have h := (Classical.choose_spec (F γ 4 hγ₀ hp)).2 (max_le hr hr) hT hBC hh hzero
      (hBudget 4 hp hr)
    obtain ⟨hI, hdrop⟩ := h.2 hγ
    refine ⟨hI.1, fun t ht => ?_⟩
    specialize hdrop t ht
    rw [intervalIntegral.integral_of_le ht.1] at hdrop
    exact hdrop
  refine ⟨fun γ p hγ hp hpr _ => hDrop γ p hγ hp hpr,
    ⟨(hDiss 4 le_rfl).1, fun γ hγ => (hDiss γ hγ).2⟩, ?_⟩
  intro γ₁ hγ₁ Aplus Bplus hBplus t ht
  let D := deterministicDecrease S r γ₁ (c γ₁ 4) (c 3 r) t Bplus (B + C) h₀ h
  change 0 ≤ D ∧ D ≤ _
  obtain ⟨hE₀, hEt, hCurv⟩ := higgsDecrease_curvature_drop S hBplus ht.1
  have hLp₀ := hh.2.1
  have hLpt : MemLp (h t) (ENNReal.ofReal r) volume := by
    rcases ht.1.eq_or_lt with heq | hpos
    · subst t
      rw [hzero]
      exact hLp₀
    · have hct := continuous_of_continuous_comp_torusProj
        (contDiff_torus_slice_of_contDiffOn_lift hh.1.1 ⟨hpos, ht.2⟩).continuous
      exact hct.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hFour : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  have hLpFour : (4 : ℝ≥0∞) ≤ ENNReal.ofReal r := hFour ▸ ENNReal.ofReal_le_ofReal hr
  have hγ₀ : 0 < γ₁ := by linarith
  rw [higgsDecrease_covEnergy_toReal S hγ₀.le hE₀ (hLp₀.mono_exponent hLpFour) hLp₀,
    higgsDecrease_covEnergy_toReal S hγ₀.le hEt (hLpt.mono_exponent hLpFour) hLpt, ← hzero,
    ← hFour]
  let G := ∫ s in Ioc 0 t, ∫ x : Torus2, ‖covDivCurvature S (Bplus s) x‖ ^ 2
  let K₄ := c γ₁ 4 * N 4 0 ^ (γ₁ + 2) * t
  let Kᵣ := c 3 r * N r 0 ^ (3 + 2 : ℝ) * t
  let J := γ₁ * N 4 t ^ (γ₁ - 4) * higgsFourDissipation S t (B + C) h
  have hD : D = 2 * G + (if 1 ≤ N r 0 then Kᵣ else 0) +
      (if 1 ≤ N 4 0 then max J K₄ else 0) := by
    simp only [D, deterministicDecrease, G, N, hzero, hFour, K₄, Kᵣ, J]
  have hp₄ : (2 : ℝ) ≤ 4 := by norm_num
  have hpr : 2 ≤ r := hp₄.trans hr
  have hK₄ : 0 ≤ K₄ := mul_nonneg
    (mul_nonneg (hc γ₁ 4 hγ₀ hp₄).le (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ht.1
  have hKᵣ : 0 ≤ Kᵣ := mul_nonneg
    (mul_nonneg (hc 3 r (by norm_num) hpr).le (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ht.1
  have hG : 0 ≤ G := setIntegral_nonneg measurableSet_Ioc fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have hDrop₄ : K₄ ≤ N 4 0 ^ γ₁ - N 4 t ^ γ₁ := hDrop γ₁ 4 hγ₀ hp₄ hr t ht
  have hDropᵣ : Kᵣ ≤ N r 0 ^ (3 : ℝ) - N r t ^ (3 : ℝ) :=
    hDrop 3 r (by norm_num) hpr le_rfl t ht
  rw [hD]
  constructor
  · apply add_nonneg (add_nonneg (mul_nonneg zero_le_two hG) ?_) <;>
      split_ifs <;> first | exact hKᵣ | exact hK₄.trans (le_max_right _ _) | exact le_rfl
  · have hrTerm : (if 1 ≤ N r 0 then Kᵣ else 0) ≤ N r 0 ^ (3 : ℝ) - N r t ^ (3 : ℝ) := by
      split_ifs
      · exact hDropᵣ
      · exact hKᵣ.trans hDropᵣ
    have h₄Term : (if 1 ≤ N 4 0 then max J K₄ else 0) ≤ N 4 0 ^ γ₁ - N 4 t ^ γ₁ := by
      split_ifs
      · exact max_le ((hDiss γ₁ hγ₁).2 t ht) hDrop₄
      · exact hK₄.trans hDrop₄
    change 2 * G = _ at hCurv
    change _ ≤ _ + N 4 0 ^ γ₁ + N r 0 ^ (3 : ℝ) + 10 -
      (_ + N 4 t ^ γ₁ + N r t ^ (3 : ℝ) + 10)
    linarith only [hCurv, hrTerm, h₄Term]

/-- Internal (S3).
[S3] `pr:shiggsdet_decrease` (L6763–6775) and `e:Dec_lower_bound` (L7280–7287), with
`e:dec_defn` (L7267–7272). F2 applied: the dissipation density is integrable on (0, T].
Default placement of `∃ c` (Q4). -/
theorem largeHiggs_drops_and_deterministicDecrease_le_internal (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ᶠ ϰ : ℝ in 𝓝[>] (0 : ℝ),
      let κ := kappaOf ϰ
      let r := rOf ϰ
      ∃ c₁ ∈ Ioc (0 : ℝ) 1, ∃ c : ℝ → ℝ → ℝ,
        (∀ γ p : ℝ, 0 < γ → 2 ≤ p → p ≤ r → 0 < c γ p) ∧
        ∀ {T : ℝ}, 0 < T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
          {H h : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
          IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S T B C H H₀ →
          IsHiggsDataSplit r H₀ h₀ Hrough₀ → IsLargeHiggs S r T B C h₀ h → h 0 = h₀ →
          deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ →
          let N := fun (p t : ℝ) => (eLpNorm (h t) (ENNReal.ofReal p) volume).toReal
          (∀ γ p : ℝ, 0 < γ → 2 ≤ p → p ≤ r → 1 ≤ N r 0 →
            ∀ t ∈ Icc 0 T, c γ p * N p 0 ^ (γ + 2) * t ≤ N p 0 ^ γ - N p t ^ γ) ∧
          (IntegrableOn (fun s => ∫ x : Torus2, ‖h s x‖ ^ 2 *
              (∑ j : Fin 2, ‖covD (higgsAct S) ((B + C) s) j (h s) x‖ ^ 2)) (Ioc 0 T) ∧
            ∀ γ : ℝ, 4 ≤ γ → ∀ t ∈ Icc 0 T,
              γ * N 4 t ^ (γ - 4) * higgsFourDissipation S t (B + C) h ≤
                N 4 0 ^ γ - N 4 t ^ γ) ∧
          (∀ γ₁ : ℝ, 4 ≤ γ₁ →
            ∀ {Aplus : Torus2 → OneFormVal 𝔤} {Bplus : ℝ → Torus2 → OneFormVal 𝔤},
            IsSmoothYMFlowFrom S Aplus Bplus → ∀ t ∈ Icc 0 T,
              let D := deterministicDecrease S r γ₁ (c γ₁ 4) (c 3 r) t Bplus (B + C) h₀ h
              0 ≤ D ∧ D ≤ (covEnergy S r γ₁ 3 Aplus h₀).toReal -
                (covEnergy S r γ₁ 3 (Bplus t) (h t)).toReal) := by
  obtain ⟨c, hc, h⟩ := largeHiggs_drops_and_deterministicDecrease_le_uniform_internal S
  filter_upwards [h] with C₀ hC₀
  filter_upwards [hC₀] with ϰ hϰ
  obtain ⟨c₁, hc₁, hest⟩ := hϰ
  exact ⟨c₁, hc₁, c, fun γ p hγ hp _ => hc γ p hγ hp, hest⟩

end YangMillsGlobal.Proofs

end
