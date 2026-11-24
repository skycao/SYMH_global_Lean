module

public import YangMillsGlobal.Heat.StationaryMehlerDuhamelPairing
public import YangMillsGlobal.Heat.StationaryMehlerLocalizedRemainderRegularity

import Mathlib.Tactic.Abel
import YangMillsGlobal.Heat.StationaryMehlerRemainderTrace
import YangMillsGlobal.Heat.StationaryMehlerTerminalTrace

/-! # Duhamel pairing for the actual localized time-zero Mehler remainder

The two boundary traces and the interior Green identity give the representation
under time integrability of the residual pairing (TeX L5946 and L5969–5975). -/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal Duhamel representation of the actual cutoff remainder whenever
its residual pairing is interval integrable. -/
theorem inner_localizedMehlerTimeZeroRemainder_eq_intervalIntegral
    (S : YMHSetting n 𝔤 V) {T : ℝ} {B : ℝ → Torus2 → OneFormVal 𝔤}
    (hB : IsYMFlowOn S (Icc 0 T) B)
    {q : ℝ → Torus2 → ℝ → Torus2 → OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤}
    (hq : IsCovHeatKernelCurv S S.bracket T B q) (y : Fin 2 → ℝ) (e : OneFormVal 𝔤)
    {ψ χ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {ρ : ℝ} (hρ : ρ < Real.pi) (hψρ : tsupport ψ ⊆ {z | ∀ i, |z i| ≤ ρ})
    (hψ0 : ψ 0 = 1) (hχ : ContDiff ℝ 2 χ)
    (hχs : tsupport χ ⊆ Metric.closedBall 0 (1 / 10)) (hχ0 : χ 0 = 1)
    {b : ℝ} (hb : b ∈ Ioo 0 T) (x : Fin 2 → ℝ) (w : OneFormVal 𝔤) :
    let u := localizedMehlerTimeZeroRemainder S hB q y e ψ χ
    let X := curvature S (B 0) (torusProj y) 0 1
    let v (s : ℝ) (z : Fin 2 → ℝ) :=
      (stationaryMehlerFTheta (S.bracket X) (S.inner_bracket_left X) s z b x).adjoint w
    let g (s : ℝ) (z : Fin 2 → ℝ) :=
      deriv (fun r => u r z) s - stationaryPhasedOpV (S.bracket X) (u s) z
    IntervalIntegrable (fun s => ∫ z, inner ℝ (g s z) (v s z)) volume 0 b →
      inner ℝ (u b x) w = ∫ s in (0 : ℝ)..b, ∫ z, inner ℝ (g s z) (v s z) := by
  intro u X v g hint
  let K := Metric.closedBall (0 : Fin 2 → ℝ) (1 / 10)
  have hU : ContDiffOn ℝ 2 (Function.uncurry u) (Ioo 0 T ×ˢ univ) :=
    contDiffOn_localizedMehlerTimeZeroRemainder S hB hq y e hψ hρ hψρ hχ
  have hD : ContinuousOn (fun p : ℝ × (Fin 2 → ℝ) => deriv (fun r => u r p.2) p.1)
      (Ioo 0 T ×ˢ univ) :=
    continuousOn_deriv_localizedMehlerTimeZeroRemainder S hB hq y e hψ hρ hψρ hχ
  have hSupport (s : ℝ) : tsupport (u s) ⊆ K :=
    (tsupport_localizedMehlerTimeZeroRemainder_subset S hB (q := q) y e
      (ψ := ψ) (χ := χ) s).trans hχs
  have hInterior : Ioo 0 b ⊆ Ioo 0 T := fun _ hs => ⟨hs.1, hs.2.trans hb.2⟩
  have hTerminal : Icc (b / 2) b ⊆ Ioo 0 T := fun _ hs =>
    ⟨(half_pos hb.1).trans_le hs.1, hs.2.trans_lt hb.2⟩
  have hSlice (s : ℝ) (hs : s ∈ Ioo 0 b) : ContDiff ℝ 2 (u s) :=
    hU.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z =>
      ⟨hInterior hs, mem_univ z⟩)
  have hSum (s : ℝ) (z : Fin 2 → ℝ) :
      stationaryPhasedOpV (S.bracket X) (u s) z + g s z = deriv (fun r => u r z) s := by
    dsimp only [g]
    abel
  have hPDE (s : ℝ) (hs : s ∈ Ioo 0 b) (z : Fin 2 → ℝ) :
      HasDerivAt (fun r => u r z) (stationaryPhasedOpV (S.bracket X) (u s) z + g s z) s := by
    have hLine : ContDiff ℝ 2 (fun r : ℝ => (r, z)) := contDiff_id.prodMk contDiff_const
    have hLineMaps : MapsTo (fun r : ℝ => (r, z)) (Ioo 0 T) (Ioo 0 T ×ˢ univ) :=
      fun _ hr => ⟨hr, mem_univ z⟩
    have hUz : ContDiffOn ℝ 2 (fun r => u r z) (Ioo 0 T) :=
      hU.comp hLine.contDiffOn hLineMaps
    rw [hSum]
    exact ((hUz.contDiffAt (isOpen_Ioo.mem_nhds (hInterior hs))).differentiableAt
      (by norm_num)).hasDerivAt
  have hLower : Tendsto (fun s => ∫ z, inner ℝ (u s z) (v s z)) (𝓝[>] 0) (𝓝 0) := by
    have hTrace := tendsto_integral_inner_phased_test_localizedMehlerRemainder_zero
      S (hb.1.trans hb.2) hB hq y e hψ.continuous hρ hψρ hψ0
      hχ.continuous hχs hχ0 hb.1 x w
    refine hTrace.congr' (Eventually.of_forall fun s => ?_)
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      simp only [u, v, X, localizedMehlerTimeZeroRemainder, adjoint_stationaryMehlerFTheta]
      exact real_inner_comm _ _
  have hUpper : Tendsto (fun s => ∫ z, inner ℝ (u s z) (v s z)) (𝓝[<] b)
      (𝓝 (inner ℝ (u b x) w)) :=
    tendsto_integral_inner_stationaryMehlerFTheta_adjoint (S.inner_bracket_left X)
      (half_lt_self hb.1) (isCompact_closedBall _ _)
      (hU.continuousOn.mono (prod_mono hTerminal Subset.rfl))
      (fun s _ => hSupport s) x w
  have hFTC := intervalIntegral_inner_adjoint_stationaryMehlerFTheta_eq_sub
    (S.inner_bracket_left X) hb.1 (le_rfl : b ≤ b) (isCompact_closedBall (0 : Fin 2 → ℝ) _)
    (K := K) (u := u) (g := g)
    (fun s _ z hz => image_eq_zero_of_notMem_tsupport (fun h => hz (hSupport s h))) hSlice
    (hU.continuousOn.mono (prod_mono hInterior Subset.rfl))
    (by simpa only [hSum] using hD.mono (prod_mono hInterior Subset.rfl))
    hPDE x w hint hLower hUpper
  simpa only [sub_zero] using hFTC.symm

end YangMillsGlobal
