module

public import YangMillsGlobal.Heat.HigherCurvatureKernelComparison
import YangMillsGlobal.YMFlow.RoughBackgroundCovariantDuhamel
import YangMillsGlobal.Heat.CurvatureNormTransfer
import YangMillsGlobal.YMFlow.Bracket

/-!
# Smooth time-zero kernel for the stationary Mehler comparison

The separated closed-source kernel has a single trace for the terminal words of
length zero and one. The Gaussian constants and the curvature losses are uniform
as the terminal time varies on the original smooth slab up to time one.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace YangMillsGlobal.Proofs

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L5953–5973 inputs: bounds on `𝔮_B` and `∇𝔮_B` at source time `0`).
For every terminal time `b ∈ (0, T]` with `b ≤ 1` there is a jointly smooth closed-source
trace `K` of the actual kernel, with `K 0 y x` the limit of `q r y b x` as `r → 0⁺`, and the
near-diagonal Gaussian bound for the terminal words of length `0` and `1`. The constants
`c, C` and the factors `gronwallFactor … 0 T`, `curvNorm … 0 T 1` do not depend on `b`. -/
theorem eventually_exists_timeZeroTrace_curvatureKernel_gaussian
    (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}, IsYMFlowOn S (Icc 0 T) B →
      ∀ {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤},
        IsCovHeatKernelCurv S S.bracket T B q →
        ∀ b ∈ Ioc 0 T, b ≤ 1 →
        ∃ K : ℝ → Torus2 → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤,
          ContDiffOn ℝ (⊤ : ℕ∞)
            (fun p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
              K p.1 (torusProj p.2.1) (torusProj p.2.2)) (Icc 0 (b / 2) ×ˢ univ) ∧
          (∀ r ∈ Ioc 0 (b / 2), ∀ y x, K r y x = q r y b x) ∧
          (∀ y x, Tendsto (fun r => q r y b x) (𝓝[>] 0) (𝓝 (K 0 y x))) ∧
          ∀ (y x : Torus2) (w : List (Fin 2)), w.length ≤ 1 →
            ENNReal.ofReal
                ‖covariantDerivativeKernelWord (oneFormAct S.bracket) (B b) (K 0 y) w x‖ ≤
              ENNReal.ofReal C * gronwallFactor C₀ (fun r => curvature S (B r)) 0 T *
              (1 + curvNorm S B (fun r => curvature S (B r)) 0 T 1) *
              ENNReal.ofReal (b ^ (-((w.length : ℝ) + 2) / 2) *
                Real.exp (-(c * dist x y ^ 2 / b))) := by
  filter_upwards [eventually_exists_curvatureKernel_closed_source_terminalWord_gaussian S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hC₀ hC₀0
  obtain ⟨c, hc, hk⟩ := hC₀
  obtain ⟨C₁, hC₁, h₀⟩ := hk 0
  obtain ⟨C₂, hC₂, h₁⟩ := hk 1
  refine ⟨c, max C₁ C₂, hc, lt_max_of_lt_left hC₁, ?_⟩
  intro T B hB q hq b hb hb₁
  have ha : (0 : ℝ) < b / 2 := half_pos hb.1
  have hab : b / 2 < b := half_lt_self hb.1
  obtain ⟨K, hK, hKq⟩ := exists_curvatureKernel_closed_source_joint S S.bracket
    S.inner_bracket_left ha hab hb.2
    (hB.1.mono (Set.prod_mono (Icc_subset_Icc_right hb.2) Subset.rfl)) hq
  refine ⟨K, hK, hKq, fun y x => ?_, fun y x w hw => ?_⟩
  · obtain ⟨η, rfl⟩ := torusProj_surjective y
    obtain ⟨ξ, rfl⟩ := torusProj_surjective x
    have hc' : ContinuousOn (fun r => K r (torusProj η) (torusProj ξ)) (Icc 0 (b / 2)) :=
      hK.continuousOn.comp (continuous_id.prodMk (continuous_const (y := (η, ξ)))).continuousOn
        (fun _ hr => ⟨hr, mem_univ _⟩)
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 (b / 2)] 0 := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT ha]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    refine ((hc' 0 ⟨le_rfl, ha.le⟩).tendsto.mono_left hle).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT ha] with r hr
    exact hKq r hr _ _
  · have hGr : gronwallFactor C₀ (fun r => curvature S (B r)) 0 b ≤
        gronwallFactor C₀ (fun r => curvature S (B r)) 0 T :=
      gronwallFactor_mono_interval hC₀0 _ le_rfl hb.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hw with h | h
    · have hw₀ := h₀ ha hab hb.2 hb₁ hB hq K hK hKq y x w h
      rw [pow_zero, mul_one] at hw₀
      rw [h]
      exact hw₀.trans (mul_le_mul' ((mul_le_mul'
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)) hGr).trans
        (le_mul_of_one_le_right' le_self_add)) le_rfl)
    · have hw₁ := h₁ ha hab hb.2 hb₁ hB hq K hK hKq y x w h
      rw [pow_one] at hw₁
      rw [h]
      exact hw₁.trans (mul_le_mul' (mul_le_mul' (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (le_max_right _ _)) hGr) le_rfl) le_rfl)

end YangMillsGlobal.Proofs
