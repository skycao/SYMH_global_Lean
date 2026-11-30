/-
Copyright (c) 2026 Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao. All rights reserved.
Released under the PolyForm Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: SYMH contributors
-/
module

public import YangMillsGlobal.Deterministic.System

import YangMillsGlobal.Deterministic.ConnectionCorrection
import YangMillsGlobal.Deterministic.SystemEstimates
import YangMillsGlobal.Deterministic.SystemRestriction
import YangMillsGlobal.Global.AdmissibleHorizonHeatJets
import YangMillsGlobal.Heat.CurvatureNormTransfer

/-! # Bootstrap estimates for deterministic system prefixes

The two scaled continuity norms satisfy a coupled continuity argument on each
constructed prefix. The full-horizon losses control both norms and leave the
margin required for the connection energy estimate (L6923–6965).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace YangMillsGlobal.Proofs

private theorem scaledBootstrapBounds (k E : ℝ) (hk : 1 ≤ k) (hE : 0 < E) :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∃ Q Y : ℝ, 0 < Q ∧ 0 < Y ∧
      ∀ {U : ℝ}, 0 < U → ∀ {q y w : ℝ → ℝ},
        ContinuousOn q (Icc 0 U) → ContinuousOn y (Icc 0 U) →
        ContinuousOn w (Icc 0 U) → q 0 = 0 → y 0 = 0 →
        (∀ t ∈ Icc 0 U, w t ∈ Icc 0 c) →
        (∀ t ∈ Ioc 0 U, 0 ≤ q t ∧ 0 ≤ y t ∧
          q t ≤ k * (y t ^ 2 * (1 + q t) + q t ^ 2 + q t ^ 3) ∧
          y t ≤ k * (w t + y t * q t * (1 + q t) + y t ^ 3)) →
        ∀ t ∈ Ioc 0 U, q t ≤ Q * w t ^ 2 ∧ y t ≤ Y * w t ∧
          E * (q t + q t ^ 2) ≤ 1 / 2 := by
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  let Y := 4 * k
  let Q := 8 * k * Y ^ 2
  have hY : 0 < Y := by dsimp [Y]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  let D := 1 + Q + 4 * k * Q + 2 * k * (2 * Q + Y ^ 2) + 4 * E * Q
  have hD : 0 < D := by dsimp [D]; positivity
  have hConnCost : 0 ≤ 4 * k * Q := by positivity
  have hHiggsCost : 0 ≤ 2 * k * (2 * Q + Y ^ 2) := by positivity
  have hEnergyCost : 0 ≤ 4 * E * Q := by positivity
  have hD₁ : 1 ≤ D := by dsimp only [D]; linarith only [hQ, hConnCost, hHiggsCost, hEnergyCost]
  have hDQ : Q ≤ D := by dsimp only [D]; linarith only [hConnCost, hHiggsCost, hEnergyCost]
  have hDconn : 4 * k * Q ≤ D := by
    dsimp only [D]
    linarith only [hQ, hHiggsCost, hEnergyCost]
  have hDhiggs : 2 * k * (2 * Q + Y ^ 2) ≤ D := by
    dsimp only [D]
    linarith only [hQ, hConnCost, hEnergyCost]
  have hDenergy : 4 * E * Q ≤ D := by
    dsimp only [D]
    linarith only [hQ, hConnCost, hHiggsCost]
  let c := (2 * D)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hcost {a : ℝ} (ha : a ≤ D) : a * (2 * c) ≤ 1 := by
    have heq : D * (2 * c) = 1 := by dsimp [c]; field_simp
    exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans_eq heq
  have hunit : 2 * c ≤ 1 := by
    simpa only [one_mul] using hcost hD₁
  have hscale {s a : ℝ} (hs : s ∈ Icc 0 (2 * c)) (ha : 0 ≤ a) (haD : a ≤ D) :
      a * s ^ 2 ≤ 1 := by
    have hsq : s ^ 2 ≤ s := by simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left (hs.2.trans hunit) hs.1
    exact (mul_le_mul_of_nonneg_left (hsq.trans hs.2) ha).trans (hcost haD)
  refine ⟨c, ⟨hc, by linarith⟩, Q, Y, hQ, hY, ?_⟩
  intro U hU q y w hqCont hyCont hwCont hqZero hyZero hw hineq
  -- A positive perturbation makes both thresholds strict even when the data vanish.
  have hstrict (ε : ℝ) (hε : ε ∈ Ioc 0 c) :
      ∀ t ∈ Icc 0 U, q t < Q * (w t + ε) ^ 2 ∧ y t < Y * (w t + ε) := by
    let b (t : ℝ) := q t - Q * (w t + ε) ^ 2
    let d (t : ℝ) := y t - Y * (w t + ε)
    have hb : ContinuousOn b (Icc 0 U) :=
      hqCont.sub (continuousOn_const.mul ((hwCont.add continuousOn_const).pow 2))
    have hd : ContinuousOn d (Icc 0 U) :=
      hyCont.sub (continuousOn_const.mul (hwCont.add continuousOn_const))
    have hinitial : b 0 < 0 ∧ d 0 < 0 := by
      have : 0 < w 0 + ε := add_pos_of_nonneg_of_pos (hw 0 ⟨le_rfl, hU.le⟩).1 hε.1
      dsimp [b, d]
      rw [hqZero, hyZero]
      exact ⟨sub_neg.mpr (by positivity), sub_neg.mpr (by positivity)⟩
    have himprove (t : ℝ) (ht : t ∈ Icc 0 U) (hb' : b t ≤ 0) (hd' : d t ≤ 0) :
        b t < 0 ∧ d t < 0 := by
      obtain rfl | ht₀ := ht.1.eq_or_lt
      · exact hinitial
      let s := w t + ε
      have hs₀ : 0 < s := add_pos_of_nonneg_of_pos (hw t ht).1 hε.1
      have hs : s ∈ Icc 0 (2 * c) := ⟨hs₀.le, by dsimp [s]; linarith [(hw t ht).2, hε.2]⟩
      have hws : w t ≤ s := le_add_of_nonneg_right hε.1.le
      have hq : q t ≤ Q * s ^ 2 := sub_nonpos.mp hb'
      have hy : y t ≤ Y * s := sub_nonpos.mp hd'
      obtain ⟨hq₀, hy₀, hqPoly, hyPoly⟩ := hineq t ⟨ht₀, ht.2⟩
      have hq₁ : q t ≤ 1 :=
        hq.trans (hscale hs hQ.le hDQ)
      have hqArg : 1 + q t ≤ 2 := by linarith only [hq₁]
      have hqCube : q t ^ 3 ≤ q t ^ 2 := by
        simpa only [pow_succ, mul_one] using mul_le_mul_of_nonneg_left hq₁ (sq_nonneg (q t))
      have hySq : y t ^ 2 ≤ Y ^ 2 * s ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hy₀ hy 2
      have hqAbs : 2 * k * q t ≤ 1 / 2 := by
        have h₁ := mul_le_mul_of_nonneg_left hq (show 0 ≤ 2 * k by positivity)
        have h₂ := hscale hs hConnCost hDconn
        linarith only [show 2 * k * (Q * s ^ 2) = (4 * k * Q * s ^ 2) / 2 by ring, h₁, h₂]
      have hyAbs : k * (2 * q t + y t ^ 2) ≤ 1 / 2 := by
        have h₁ : 2 * q t + y t ^ 2 ≤ (2 * Q + Y ^ 2) * s ^ 2 := by
          linarith only [hq, hySq, show (2 * Q + Y ^ 2) * s ^ 2 =
            2 * (Q * s ^ 2) + Y ^ 2 * s ^ 2 by ring]
        have h₂ := mul_le_mul_of_nonneg_left h₁ hk₀.le
        have h₃ := hscale hs hHiggsCost hDhiggs
        linarith only [h₂, h₃, show 2 * k * (2 * Q + Y ^ 2) * s ^ 2 =
          2 * (k * ((2 * Q + Y ^ 2) * s ^ 2)) by ring]
      have hqStep : q t ≤ 2 * k * y t ^ 2 + (1 / 2) * q t := calc
        q t ≤ k * (y t ^ 2 * 2 + q t ^ 2 + q t ^ 2) :=
          hqPoly.trans (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add
              (mul_le_mul_of_nonneg_left hqArg (sq_nonneg (y t))) le_rfl) hqCube) hk₀.le)
        _ = 2 * k * y t ^ 2 + (2 * k * q t) * q t := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hqAbs hq₀)
      have hyStep : y t ≤ k * s + (1 / 2) * y t := calc
        y t ≤ k * (s + y t * q t * 2 + y t ^ 3) :=
          hyPoly.trans (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add hws
              (mul_le_mul_of_nonneg_left hqArg (mul_nonneg hy₀ hq₀))) le_rfl) hk₀.le)
        _ = k * s + (k * (2 * q t + y t ^ 2)) * y t := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hyAbs hy₀)
      refine ⟨sub_neg.mpr ?_, sub_neg.mpr ?_⟩
      · calc
          q t ≤ 4 * k * y t ^ 2 := by linarith only [hqStep]
          _ ≤ 4 * k * (Y ^ 2 * s ^ 2) :=
            mul_le_mul_of_nonneg_left hySq (by positivity)
          _ < Q * s ^ 2 := by dsimp [Q]; linarith only [show 0 < k * Y ^ 2 * s ^ 2 by positivity]
      · have hsK : 0 < k * s := mul_pos hk₀ hs₀
        change y t < (4 * k) * s
        linarith only [hyStep, hsK]
    intro t ht
    obtain ⟨hb', hd'⟩ := continuity_argument_two hU.le hb hd hinitial himprove t ht
    exact ⟨sub_neg.mp hb', sub_neg.mp hd'⟩
  intro t ht
  have ht' : t ∈ Icc 0 U := ⟨ht.1.le, ht.2⟩
  have hlimQ : Tendsto (fun ε : ℝ => Q * (w t + ε) ^ 2) (𝓝[>] 0) (𝓝 (Q * w t ^ 2)) := by
    have hcont : Continuous (fun ε : ℝ => Q * (w t + ε) ^ 2) := by fun_prop
    simpa only [add_zero] using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlimY : Tendsto (fun ε : ℝ => Y * (w t + ε)) (𝓝[>] 0) (𝓝 (Y * w t)) := by
    have hcont : Continuous (fun ε : ℝ => Y * (w t + ε)) := by fun_prop
    simpa only [add_zero] using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hε : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Ioc 0 c := Ioc_mem_nhdsGT hc
  have hq : q t ≤ Q * w t ^ 2 :=
    ge_of_tendsto hlimQ (hε.mono fun ε hε' => (hstrict ε hε' t ht').1.le)
  have hy : y t ≤ Y * w t :=
    ge_of_tendsto hlimY (hε.mono fun ε hε' => (hstrict ε hε' t ht').2.le)
  have hwt : w t ∈ Icc 0 (2 * c) := ⟨(hw t ht').1, by linarith [(hw t ht').2]⟩
  have hq₁ : q t ≤ 1 := hq.trans (hscale hwt hQ.le hDQ)
  have hqSq : q t ^ 2 ≤ q t := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left hq₁ (hineq t ht).1
  refine ⟨hq, hy, ?_⟩
  have henergy := hscale hwt hEnergyCost hDenergy
  calc
    E * (q t + q t ^ 2) ≤ E * (Q * w t ^ 2 + Q * w t ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hq (hqSq.trans hq)) hE.le
    _ = (4 * E * Q * w t ^ 2) / 2 := by ring
    _ ≤ 1 / 2 := by linarith

private theorem normalizeBootstrapEstimates {k m b D w q y : ℝ} (hk : 0 ≤ k) (hm : 1 ≤ m)
    (hb : 1 ≤ b) (hD : 1 ≤ D) (hLoss : b * D ^ 2 ≤ m) (hq₀ : 0 ≤ q) (hy₀ : 0 ≤ y)
    (hq : q ≤ k * b * (y ^ 2 * (1 + q) + q ^ 2 + q ^ 3))
    (hy : y ≤ k * D * (w + y * q * (1 + q) + y ^ 3)) :
    let x := m * q
    let z := m / D * y
    x ≤ k * (z ^ 2 * (1 + x) + x ^ 2 + x ^ 3) ∧
      z ≤ k * (m * w + z * x * (1 + x) + z ^ 3) := by
  intro x z
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hD₀ : 0 < D := zero_lt_one.trans_le hD
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hDsq : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have hb' : b ≤ m := (le_mul_of_one_le_right hb₀.le hDsq).trans hLoss
  have hDsq' : D ^ 2 ≤ m := (le_mul_of_one_le_left (sq_nonneg D) hb).trans hLoss
  have hD' : D ≤ m := by
    rw [pow_two] at hDsq'
    exact (le_mul_of_one_le_right hD₀.le hD).trans hDsq'
  have hqx : q ≤ x := le_mul_of_one_le_left hq₀ hm
  have hDx : D * q ≤ x := mul_le_mul_of_nonneg_right hD' hq₀
  have harg : 1 + q ≤ 1 + x := add_le_add le_rfl hqx
  have hScaleY : m * b * y ^ 2 ≤ z ^ 2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hD₀ 2)
    calc
      m * b * y ^ 2 * D ^ 2 = b * D ^ 2 * (m * y ^ 2) := by ring
      _ ≤ m * (m * y ^ 2) := mul_le_mul_of_nonneg_right hLoss (by positivity)
      _ = z ^ 2 * D ^ 2 := by dsimp only [z]; field_simp
  have hScaleQ : m * b * q ^ 2 ≤ x ^ 2 := calc
    _ ≤ m * m * q ^ 2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb' hm₀.le) (sq_nonneg q)
    _ = x ^ 2 := by dsimp only [x]; ring
  have hScaleQCube : m * b * q ^ 3 ≤ x ^ 3 := calc
    _ = (m * b * q ^ 2) * q := by ring
    _ ≤ x ^ 2 * x := mul_le_mul hScaleQ hqx hq₀ (sq_nonneg x)
    _ = x ^ 3 := by ring
  have hScaleYCube : m * y ^ 3 ≤ z ^ 3 := by
    apply le_of_mul_le_mul_right _ (pow_pos hD₀ 3)
    have hDcube : D ^ 3 ≤ m ^ 2 := by
      rw [pow_succ D 2, pow_two m]
      exact mul_le_mul hDsq' hD' hD₀.le hm₀.le
    calc
      m * y ^ 3 * D ^ 3 = D ^ 3 * (m * y ^ 3) := by ring
      _ ≤ m ^ 2 * (m * y ^ 3) := mul_le_mul_of_nonneg_right hDcube (by positivity)
      _ = z ^ 3 * D ^ 3 := by dsimp only [z]; field_simp
  constructor
  · calc
      x ≤ m * (k * b * (y ^ 2 * (1 + q) + q ^ 2 + q ^ 3)) :=
        mul_le_mul_of_nonneg_left hq hm₀.le
      _ = k * (m * b * y ^ 2 * (1 + q) + m * b * q ^ 2 + m * b * q ^ 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add (mul_le_mul hScaleY harg (by positivity) (sq_nonneg z)) hScaleQ)
        hScaleQCube) hk
  · have hz₀ : 0 ≤ z := by dsimp only [z]; positivity
    calc
      z ≤ (m / D) * (k * D * (w + y * q * (1 + q) + y ^ 3)) :=
        mul_le_mul_of_nonneg_left hy (by positivity)
      _ = k * (m * w + z * (D * q) * (1 + q) + m * y ^ 3) := by
        dsimp only [z]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hDx hz₀) harg
          (by positivity) (by dsimp only [x]; positivity))) hScaleYCube) hk

private theorem scaleBootstrapEstimates {t κ r Kconn Kreg Krough k : ℝ} (ht : 0 < t)
    (hKconn : 0 < Kconn) (hKreg : 0 < Kreg) (hKrough : 0 < Krough)
    (hconnK : Kconn ≤ k) (hregK : Kreg ≤ k) (hroughK : Krough ≤ k)
    {M P A R B₂ D : ℝ≥0∞} (hMt : M < ⊤) (hPt : P < ⊤) (hAFin : A < ⊤)
    (hRFin : R < ⊤) (hB₂Fin : B₂ < ⊤) (hDFin : D < ⊤)
    (hConnBound : M ≤ ENNReal.ofReal Kconn * B₂ *
      (ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * M ^ 2 + ENNReal.ofReal t * M ^ 3 +
        ENNReal.ofReal (t ^ (1 / 2 - κ)) * P ^ 2 *
          (1 + ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * M)))
    (hHiggsBound : P ≤ ENNReal.ofReal Kreg * D *
      (ENNReal.ofReal (t ^ (κ / 2 - 1 / r)) * A +
        P * ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * M *
          (1 + ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * M) +
        ENNReal.ofReal (t ^ (1 - κ)) * P ^ 3) + ENNReal.ofReal Krough * D * R) :
    let σ := t ^ (1 / 2 : ℝ)
    let τ := t ^ ((1 - κ) / 2)
    let q := σ * M.toReal
    let y := τ * P.toReal
    let a := t ^ (1 / 2 - 1 / r) * A.toReal
    let z := τ * R.toReal
    q ≤ k * B₂.toReal * (y ^ 2 * (1 + q) + q ^ 2 + q ^ 3) ∧
      y ≤ k * D.toReal * (a + z + y * q * (1 + q) + y ^ 3) := by
  intro σ τ q y a z
  let b := B₂.toReal
  let d := D.toReal
  have hOfRealPow (p : ℝ) : (ENNReal.ofReal (t ^ p)).toReal = t ^ p :=
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le p)
  have hConnReal : M.toReal ≤ Kconn * b *
      (σ * M.toReal ^ 2 + t * M.toReal ^ 3 +
        t ^ (1 / 2 - κ) * P.toReal ^ 2 * (1 + q)) := by
    have h := ENNReal.toReal_mono (by finiteness) hConnBound
    simpa (disch := finiteness) only [b, q, σ, hOfRealPow,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_add, ENNReal.toReal_one,
      ENNReal.toReal_ofReal hKconn.le, ENNReal.toReal_ofReal ht.le] using h
  have hHiggsReal : P.toReal ≤ Kreg * d *
      (t ^ (κ / 2 - 1 / r) * A.toReal + P.toReal * σ * M.toReal * (1 + q) +
        t ^ (1 - κ) * P.toReal ^ 3) + Krough * d * R.toReal := by
    have h := ENNReal.toReal_mono (by finiteness) hHiggsBound
    simpa (disch := finiteness) only [d, q, σ, hOfRealPow,
      ENNReal.toReal_ofReal hKreg.le, ENNReal.toReal_ofReal hKrough.le,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_add, ENNReal.toReal_one] using h
  have hσ : 0 ≤ σ := Real.rpow_nonneg ht.le _
  have hτ : 0 ≤ τ := Real.rpow_nonneg ht.le _
  have hσSq : σ ^ 2 = t := by
    simp only [σ, ← Real.sqrt_eq_rpow, Real.sq_sqrt ht.le]
  have hσCube : σ * t = σ ^ 3 := by rw [pow_succ, hσSq, mul_comm]
  have hτSq : σ * t ^ (1 / 2 - κ) = τ ^ 2 := by
    rw [pow_two]
    dsimp only [σ, τ]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  have hτCube : τ * t ^ (1 - κ) = τ ^ 3 := by
    dsimp only [τ]
    rw [← Real.rpow_add ht, pow_succ, pow_two, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1
    ring
  have haScale : τ * t ^ (κ / 2 - 1 / r) = t ^ (1 / 2 - 1 / r) := by
    dsimp only [τ]
    rw [← Real.rpow_add ht]
    congr 1
    ring
  constructor
  · calc
      q ≤ σ * (Kconn * b * (σ * M.toReal ^ 2 + t * M.toReal ^ 3 +
          t ^ (1 / 2 - κ) * P.toReal ^ 2 * (1 + q))) :=
        mul_le_mul_of_nonneg_left hConnReal hσ
      _ = Kconn * b * ((σ * t ^ (1 / 2 - κ)) * P.toReal ^ 2 * (1 + q) +
          (σ) ^ 2 * M.toReal ^ 2 + (σ * t) * M.toReal ^ 3) := by ring
      _ = Kconn * b * (y ^ 2 * (1 + q) + q ^ 2 + q ^ 3) := by
        rw [hτSq, hσCube]
        dsimp only [q, y]
        ring
      _ ≤ _ := by
        have hqNonneg : 0 ≤ q := mul_nonneg hσ ENNReal.toReal_nonneg
        have hyNonneg : 0 ≤ y := mul_nonneg hτ ENNReal.toReal_nonneg
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconnK
          ENNReal.toReal_nonneg) (by positivity)
  · calc
      y ≤ τ * (Kreg * d *
          (t ^ (κ / 2 - 1 / r) * A.toReal +
            P.toReal * σ * M.toReal * (1 + q) +
            t ^ (1 - κ) * P.toReal ^ 3) + Krough * d * R.toReal) :=
        mul_le_mul_of_nonneg_left hHiggsReal hτ
      _ = Kreg * d * ((τ * t ^ (κ / 2 - 1 / r)) * A.toReal +
          y * q * (1 + q) + (τ * t ^ (1 - κ)) * P.toReal ^ 3) +
          Krough * d * z := by dsimp only [y, q, z]; ring
      _ = Kreg * d * (a + y * q * (1 + q) + y ^ 3) + Krough * d * z := by
        rw [haScale, hτCube]
        dsimp only [a, y]
        ring
      _ ≤ k * d * (a + y * q * (1 + q) + y ^ 3) + k * d * z := by
        have hqNonneg : 0 ≤ q := mul_nonneg hσ ENNReal.toReal_nonneg
        have hyNonneg : 0 ≤ y := mul_nonneg hτ ENNReal.toReal_nonneg
        have haNonneg : 0 ≤ a := by dsimp only [a]; positivity
        have hzNonneg : 0 ≤ z := by dsimp only [z]; positivity
        exact add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hregK ENNReal.toReal_nonneg) (by positivity))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hroughK ENNReal.toReal_nonneg) hzNonneg)
      _ = _ := by ring

private theorem closeBootstrapPrefix {t κ r E Q Y K : ℝ} (ht : 0 < t)
    (hE : 0 < E) (hQ : 0 < Q) (hK : 0 < K) (hKq : 2 * Q ≤ K) (hKy : Y ≤ K)
    {M P A R D B₁₀ γ : ℝ≥0∞} (hMt : M < ⊤) (hPt : P < ⊤)
    (hAFin : A < ⊤) (hRFin : R < ⊤) (hDFin : D < ⊤) (hB₁₀Fin : B₁₀ < ⊤)
    (hm : 1 ≤ B₁₀.toReal) (hd₀ : 0 < D.toReal) (hγm : γ ≤ B₁₀) :
    let m := B₁₀.toReal
    let d := D.toReal
    let σ := t ^ (1 / 2 : ℝ)
    let τ := t ^ ((1 - κ) / 2)
    let a := t ^ (1 / 2 - 1 / r) * A.toReal
    let z := τ * R.toReal
    let q := σ * M.toReal
    let y := τ * P.toReal
    let w := m * (a + z)
    let x := m * q
    let v := m / d * y
    x ≤ Q * w ^ 2 → v ≤ Y * w → E * (x + x ^ 2) ≤ 1 / 2 →
    M ≤ ENNReal.ofReal K * B₁₀ *
        (ENNReal.ofReal (t ^ (1 / 2 - 2 / r)) * A ^ 2 +
          ENNReal.ofReal (t ^ (1 / 2 - κ)) * R ^ 2) ∧
      P ≤ ENNReal.ofReal K * D * (ENNReal.ofReal (t ^ (κ / 2 - 1 / r)) * A + R) ∧
      ENNReal.ofReal E * (ENNReal.ofReal (Real.sqrt t) * M +
        (ENNReal.ofReal (Real.sqrt t) * M) ^ 2) * γ ≤ 1 / 2 := by
  intro m d σ τ a z q y w x v hx hv hEnergy
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hγFin : γ < ⊤ := hγm.trans_lt hB₁₀Fin
  have hγmReal : γ.toReal ≤ m := ENNReal.toReal_mono hB₁₀Fin.ne hγm
  have hOfRealPow (p : ℝ) : (ENNReal.ofReal (t ^ p)).toReal = t ^ p :=
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le p)
  have hqBound : q ≤ Q * m * (a + z) ^ 2 := by
    apply le_of_mul_le_mul_left _ hm₀
    calc
      m * q = x := rfl
      _ ≤ Q * w ^ 2 := hx
      _ = m * (Q * m * (a + z) ^ 2) := by dsimp only [w]; ring
  have hyBound : y ≤ Y * d * (a + z) := by
    apply le_of_mul_le_mul_left _ (div_pos hm₀ hd₀)
    calc
      m / d * y = v := rfl
      _ ≤ Y * w := hv
      _ = m / d * (Y * d * (a + z)) := by
        have hd : d ≠ 0 := hd₀.ne'
        dsimp only [w]
        field_simp [hd]
  have hσ₀ : 0 < σ := Real.rpow_pos_of_pos ht _
  have hτ₀ : 0 < τ := Real.rpow_pos_of_pos ht _
  have haSq : a ^ 2 = σ * (t ^ (1 / 2 - 2 / r) * A.toReal ^ 2) := by
    dsimp only [a, σ]
    rw [mul_pow, pow_two (t ^ (1 / 2 - 1 / r)), ← Real.rpow_add ht, ← mul_assoc,
      ← Real.rpow_add ht]
    congr 2
    ring
  have hzSq : z ^ 2 = σ * (t ^ (1 / 2 - κ) * R.toReal ^ 2) := by
    dsimp only [z, σ, τ]
    rw [mul_pow, pow_two (t ^ ((1 - κ) / 2)), ← Real.rpow_add ht, ← mul_assoc,
      ← Real.rpow_add ht]
    congr 2
    ring
  have haEq : a = τ * (t ^ (κ / 2 - 1 / r) * A.toReal) := by
    dsimp only [a, τ]
    rw [← mul_assoc, ← Real.rpow_add ht]
    congr 2
    ring
  have hMReal : M.toReal ≤ K * m *
        (t ^ (1 / 2 - 2 / r) * A.toReal ^ 2 + t ^ (1 / 2 - κ) * R.toReal ^ 2) := by
    apply le_of_mul_le_mul_left _ hσ₀
    calc
      q ≤ Q * m * (a + z) ^ 2 := hqBound
      _ ≤ Q * m * (2 * (a ^ 2 + z ^ 2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (a - z)]) (by positivity)
      _ = (2 * Q) * m * (a ^ 2 + z ^ 2) := by ring
      _ ≤ K * m * (a ^ 2 + z ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKq hm₀.le)
          (by positivity)
      _ = _ := by rw [haSq, hzSq]; ring
  have hPReal : P.toReal ≤ K * d * (t ^ (κ / 2 - 1 / r) * A.toReal + R.toReal) := by
    apply le_of_mul_le_mul_left _ hτ₀
    calc
      y ≤ Y * d * (a + z) := hyBound
      _ ≤ K * d * (a + z) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKy hd₀.le) (by dsimp only [a, z, τ]; positivity)
      _ = _ := by rw [haEq]; dsimp only [z]; ring
  have hEnergyReal : E * (q + q ^ 2) * γ.toReal ≤ 1 / 2 := by
    have hqNonneg : 0 ≤ q := mul_nonneg (Real.rpow_nonneg ht.le _) ENNReal.toReal_nonneg
    have hqx : q ≤ x := le_mul_of_one_le_left hqNonneg hm
    calc
      _ ≤ E * (q + q ^ 2) * m :=
        mul_le_mul_of_nonneg_left hγmReal (by positivity)
      _ = E * (x + x * q) := by dsimp only [x]; ring
      _ ≤ E * (x + x ^ 2) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hqx
          (hqNonneg.trans hqx))) hE.le
      _ ≤ _ := hEnergy
  refine ⟨(ENNReal.toReal_le_toReal hMt.ne (by finiteness)).1 ?_,
    (ENNReal.toReal_le_toReal hPt.ne (by finiteness)).1 ?_,
    (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_⟩
  · simpa (disch := finiteness) only [m, ENNReal.toReal_mul, ENNReal.toReal_add,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hK.le, hOfRealPow] using hMReal
  · simpa (disch := finiteness) only [d, ENNReal.toReal_mul, ENNReal.toReal_add,
      ENNReal.toReal_ofReal hK.le, hOfRealPow] using hPReal
  · simpa (disch := finiteness) only [q, σ, ← Real.sqrt_eq_rpow, ENNReal.toReal_mul,
      ENNReal.toReal_add, ENNReal.toReal_pow, ENNReal.toReal_ofReal hE.le,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg t), ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat] using hEnergyReal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Internal (L6923–6965). Bootstrap every constructed prefix under the full-horizon budget,
and reserve the absorption margin for the energy estimate. -/
theorem eventually_exists_deterministicSystem_bootstrap_prefix (S : YMHSetting n 𝔤 V) :
    ∀ᶠ C₀ : ℝ in atTop, ∀ {κ r : ℝ}, 0 < κ → κ < 1 / 2 → 1 ≤ r → 1 / r < κ / 2 →
      ∀ E : ℝ, 0 < E → ∃ c₁ ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ, 0 < K ∧
        ∀ {T U : ℝ}, 0 < U → U ≤ T → T ≤ 1 →
        ∀ {B₀ : TestDual (OneFormVal 𝔤)} {B C : ℝ → Torus2 → OneFormVal 𝔤}
          {H L Lreg : ℝ → Torus2 → V} {H₀ Hrough₀ : TestDual V} {h₀ : Torus2 → V},
        IsDeterministicBackground S κ T B₀ B → IsDeterministicSystemSol S U B C H H₀ →
        IsHiggsDataSplit r H₀ h₀ Hrough₀ →
        IsCovHeatPropagation (higgsAct S) κ T B Hrough₀ L →
        IsCovHeatPropagation (higgsAct S) κ T B (H₀ - Hrough₀) Lreg →
        deterministicSmallness S C₀ κ r T B h₀ Hrough₀ ≤ ENNReal.ofReal c₁ →
        deterministicContinuityNorm (oneFormAct S.bracket) B U 0 C < ⊤ →
        deterministicContinuityNorm (higgsAct S) B U κ H < ⊤ →
        ∀ t ∈ Ioc 0 U,
          let F := fun s => curvature S (B s)
          let A := eLpNorm h₀ (ENNReal.ofReal r) volume
          let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
          let M := deterministicContinuityNorm (oneFormAct S.bracket) B t 0 C
          let P := deterministicContinuityNorm (higgsAct S) B t κ H
          let q := ENNReal.ofReal (Real.sqrt t) * M
          M ≤ ENNReal.ofReal K * gronwallPertLoss S C₀ T B 10 *
            (ENNReal.ofReal (t ^ (1 / 2 - 2 / r)) * A ^ 2 +
              ENNReal.ofReal (t ^ (1 / 2 - κ)) * R ^ 2) ∧
          P ≤ ENNReal.ofReal K * (1 + curvNorm S B F 0 T 1) ^ 2 *
            (ENNReal.ofReal (t ^ (κ / 2 - 1 / r)) * A + R) ∧
          ENNReal.ofReal E * (q + q ^ 2) * gronwallFactor C₀ F 0 T ≤ 1 / 2 := by
  filter_upwards [eventually_exists_deterministicConnectionContinuityNorm_le S,
    eventually_ge_atTop (0 : ℝ)] with C₀ hConnection hC₀
  intro κ r hκ hκ' hr hκr E hE
  obtain ⟨Kconn, hKconn, hConnection⟩ := hConnection hκ hκ'
  obtain ⟨Kreg, hKreg, hRegular⟩ := exists_regularHiggsContinuityNorm_le S hκ hκ' hr hκr.le
  obtain ⟨Krough, hKrough, hRough⟩ := exists_roughLinearHiggsContinuityNorm_le S
  let k := max 1 (max Kconn (max Kreg Krough))
  have hk : 1 ≤ k := le_max_left _ _
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hconnK : Kconn ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hregK : Kreg ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hroughK : Krough ≤ k :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨c, hc, Q, Y, hQ, hY, hBootstrap⟩ := scaledBootstrapBounds k E hk hE
  let K := max (2 * Q) Y
  have hK : 0 < K := hY.trans_le (le_max_right _ _)
  refine ⟨c, hc, K, hK, ?_⟩
  intro T U hU hUT hT₁ B₀ B C H L Lreg H₀ Hrough₀ h₀ hB hSol hSplit hL hLreg hSmall hM hP
  have hT : 0 < T := hU.trans_le hUT
  have hExpA : 0 < 1 / 2 - 1 / r := by linarith
  have hExpR : 0 < (1 - κ) / 2 := by linarith
  let F := fun s => curvature S (B s)
  let A := eLpNorm h₀ (ENNReal.ofReal r) volume
  let R := covHolderNorm (higgsAct S) κ (-κ) T B Hrough₀
  let γ := gronwallFactor C₀ F 0 T
  let F₁ := curvNorm S B F 0 T 1
  let F₂ := curvNorm S B F 0 T 2
  let D := (1 + F₁) ^ (2 : ℕ)
  let B₂ := gronwallPertLoss S C₀ T B 2
  let B₁₀ := gronwallPertLoss S C₀ T B 10
  let m := B₁₀.toReal
  let b := B₂.toReal
  let d := D.toReal
  obtain ⟨hCurvFin, hLossFin⟩ :=
    deterministicBackground_losses_lt_top (C₀ := C₀) S hκ hκ' hT hT₁ hB
  have hF₁Fin : F₁ < ⊤ := hCurvFin 1
  have hB₂Fin : B₂ < ⊤ := hLossFin 2
  have hB₁₀Fin : B₁₀ < ⊤ := hLossFin 10
  have hDFin : D < ⊤ := by dsimp only [D]; finiteness
  have hγB₂ : γ ≤ B₂ := gronwallFactor_le_gronwallPertLoss S C₀ T B 2
  have hγB₁₀ : γ ≤ B₁₀ := gronwallFactor_le_gronwallPertLoss S C₀ T B 10
  have hγ₁ : 1 ≤ γ := one_le_gronwallFactor hC₀ F 0 T
  have hB₁₀₁ : 1 ≤ B₁₀ := hγ₁.trans hγB₁₀
  have hm : 1 ≤ m := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hB₁₀Fin.ne hB₁₀₁
  have hb : 1 ≤ b := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hB₂Fin.ne (hγ₁.trans hγB₂)
  have hd : 1 ≤ d := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono hDFin.ne (one_le_pow₀ le_self_add)
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  -- The full loss absorbs the order-two loss and two Higgs curvature factors.
  have hLossCompare : B₂ * D ^ 2 ≤ B₁₀ := calc
    B₂ * D ^ 2 ≤ B₂ * ((1 + F₂) ^ (2 : ℕ)) ^ (2 : ℕ) := by
      have h12 : F₁ ≤ F₂ := curvNorm_mono_k S B F 0 T (by decide : (1 : ℕ) ≤ 2)
      exact mul_le_mul' le_rfl (pow_le_pow_left' (pow_le_pow_left' (add_le_add le_rfl h12) 2) 2)
    _ = gronwallPertLoss S C₀ T B 6 := by
      change (γ * (1 + F₂) ^ (2 : ℕ)) * ((1 + F₂) ^ (2 : ℕ)) ^ (2 : ℕ) =
        γ * (1 + F₂) ^ (6 : ℕ)
      ring
    _ ≤ B₁₀ := gronwallPertLoss_mono_k S C₀ T B (by decide : (6 : ℕ) ≤ 10)
  have hLoss : b * d ^ 2 ≤ m := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow] using
      ENNReal.toReal_mono hB₁₀Fin.ne hLossCompare
  have hAFin : A < ⊤ := hSplit.1.eLpNorm_lt_top
  change B₁₀ * (ENNReal.ofReal (T ^ (1 / 2 - 1 / r)) * A +
    ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R) ≤ ENNReal.ofReal c at hSmall
  have hRFin : R < ⊤ := by
    have hPart : ENNReal.ofReal (T ^ ((1 - κ) / 2)) * R ≤ ENNReal.ofReal c :=
      (le_add_self.trans (le_mul_of_one_le_left zero_le hB₁₀₁)).trans hSmall
    exact ENNReal.lt_top_of_mul_ne_top_right (hPart.trans_lt ENNReal.ofReal_lt_top).ne
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne'
  let M (t : ℝ) := deterministicContinuityNorm (oneFormAct S.bracket) B t 0 C
  let P (t : ℝ) := deterministicContinuityNorm (higgsAct S) B t κ H
  let σ (t : ℝ) := t ^ (1 / 2 : ℝ)
  let τ (t : ℝ) := t ^ ((1 - κ) / 2)
  let a (t : ℝ) := t ^ (1 / 2 - 1 / r) * A.toReal
  let z (t : ℝ) := τ t * R.toReal
  let q (t : ℝ) := σ t * (M t).toReal
  let y (t : ℝ) := τ t * (P t).toReal
  let w (t : ℝ) := m * (a t + z t)
  have hwT : w T ≤ c := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hSmall
    have hOfRealPow (p : ℝ) : (ENNReal.ofReal (T ^ p)).toReal = T ^ p :=
      ENNReal.toReal_ofReal (Real.rpow_nonneg hT.le p)
    simpa (disch := finiteness) only [w, m, a, z, τ, ENNReal.toReal_mul, ENNReal.toReal_add,
      ENNReal.toReal_ofReal hc.1.le, hOfRealPow] using h
  have hw (t : ℝ) (ht : t ∈ Icc 0 U) : w t ∈ Icc 0 c := by
    have htT := ht.2.trans hUT
    have ht₀ : 0 ≤ t := ht.1
    refine ⟨by dsimp only [w, a, z, τ]; positivity, ?_⟩
    refine le_trans (b := w T) ?_ hwT
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1 htT hExpA.le) ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1 htT hExpR.le) ENNReal.toReal_nonneg))
      hm₀.le
  have hwCont : ContinuousOn w (Icc 0 U) :=
    (continuous_const.mul (((Real.continuous_rpow_const hExpA.le).mul continuous_const).add
      ((Real.continuous_rpow_const hExpR.le).mul continuous_const))).continuousOn
  have hBU := isDeterministicBackground_mono_horizon hB hU hUT
  have hqCont : ContinuousOn q (Icc 0 U) :=
    continuousOn_scaled_deterministicContinuityNorm _ hU (by norm_num : (0 : ℝ) < 1 / 2)
      hBU.1.2.1.1 hSol.2.1.1 hM
  have hyCont : ContinuousOn y (Icc 0 U) :=
    continuousOn_scaled_deterministicContinuityNorm _ hU hExpR hBU.1.2.1.1 hSol.2.2.1.1 hP
  have hMFin (t : ℝ) (ht : t ≤ U) : M t < ⊤ :=
    (deterministicContinuityNorm_mono_horizon _ B 0 C ht).trans_lt hM
  have hPFin (t : ℝ) (ht : t ≤ U) : P t < ⊤ :=
    (deterministicContinuityNorm_mono_horizon _ B κ H ht).trans_lt hP
  have hq₀ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ q t := by dsimp only [q, σ]; positivity
  have hy₀ (t : ℝ) (ht : 0 ≤ t) : 0 ≤ y t := by dsimp only [y, τ]; positivity
  -- Reapply the landed estimates on each prefix, with losses bounded at the full horizon.
  have hScaled (t : ℝ) (ht : t ∈ Ioc 0 U) :
      q t ≤ k * b * (y t ^ 2 * (1 + q t) + q t ^ 2 + q t ^ 3) ∧
        y t ≤ k * d * (a t + z t + y t * q t * (1 + q t) + y t ^ 3) := by
    have htT := ht.2.trans hUT
    have ht₁ := htT.trans hT₁
    have hBt := isDeterministicBackground_mono_horizon hB ht.1 htT
    have hSolt := isDeterministicSystemSol_mono_horizon hSol ht.1 ht.2
    have hMt := hMFin t ht.2
    have hPt := hPFin t ht.2
    have hLt := isCovHeatPropagation_mono_horizon ht.1 htT hL
    have hLregt := isCovHeatPropagation_mono_horizon ht.1 htT hLreg
    have hB₂t : gronwallPertLoss S C₀ t B 2 ≤ B₂ :=
      gronwallPertLoss_mono_horizon S hC₀ B 2 htT
    have hF₁t : curvNorm S B F 0 t 1 ≤ F₁ := curvNorm_mono_interval S B F le_rfl htT 1
    have hDreg : (1 + curvNorm S B F 0 t 1) ^ (2 : ℕ) ≤ D :=
      pow_le_pow_left' (add_le_add le_rfl hF₁t) 2
    have hDrough : 1 + curvNorm S B F 0 t 1 ^ (2 : ℕ) ≤ D := calc
      _ ≤ 1 + F₁ ^ (2 : ℕ) := add_le_add le_rfl (pow_le_pow_left' hF₁t 2)
      _ ≤ D := by
        calc
          _ ≤ 1 + F₁ ^ (2 : ℕ) + 2 * F₁ := le_self_add
          _ = D := by dsimp only [D]; ring
    have hRoughBound : deterministicContinuityNorm (higgsAct S) B t κ L ≤
        ENNReal.ofReal Krough * D * R :=
      (hRough hκ hκ' ht.1 ht₁ hBt hLt).trans (mul_le_mul'
        (mul_le_mul' le_rfl hDrough) (covHolderNorm_mono_horizon _ ht.1 htT))
    have hLFin : deterministicContinuityNorm (higgsAct S) B t κ L < ⊤ :=
      hRoughBound.trans_lt (by finiteness)
    have hConnBound : M t ≤ ENNReal.ofReal Kconn * B₂ *
        (ENNReal.ofReal (σ t) * M t ^ 2 + ENNReal.ofReal t * M t ^ 3 +
          ENNReal.ofReal (t ^ (1 / 2 - κ)) * P t ^ 2 *
            (1 + ENNReal.ofReal (σ t) * M t)) :=
      (hConnection ht.1 ht₁ hBt.1.2.1 hSolt (hB₂t.trans_lt hB₂Fin)).trans
        (mul_le_mul' (mul_le_mul' le_rfl hB₂t) le_rfl)
    have hRegBound : deterministicContinuityNorm (higgsAct S) B t κ (regularHiggs H L) ≤
        ENNReal.ofReal Kreg * D *
          (ENNReal.ofReal (t ^ (κ / 2 - 1 / r)) * A +
            P t * ENNReal.ofReal (σ t) * M t * (1 + ENNReal.ofReal (σ t) * M t) +
            ENNReal.ofReal (t ^ (1 - κ)) * P t ^ 3) :=
      (hRegular ht.1 ht₁ hBt hSolt hSplit hLt hLregt hLFin hMt hPt).trans
        (mul_le_mul' (mul_le_mul' le_rfl hDreg) le_rfl)
    have hHiggsBound := (deterministicHiggsContinuityNorm_le_regular_add_rough S ht.1
      hBt.1.2.1.1 hSolt.2.2.1.1 hLt.1.1).trans (add_le_add hRegBound hRoughBound)
    exact scaleBootstrapEstimates ht.1 hKconn hKreg hKrough hconnK hregK hroughK
      hMt hPt hAFin hRFin hB₂Fin hDFin hConnBound hHiggsBound
  let x (t : ℝ) := m * q t
  let v (t : ℝ) := m / d * y t
  have hxZero : x 0 = 0 := by
    simp only [x, q, σ, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul, mul_zero]
  have hvZero : v 0 = 0 := by
    simp only [v, y, τ, Real.zero_rpow hExpR.ne', zero_mul, mul_zero]
  have hProfile (t : ℝ) (ht : t ∈ Ioc 0 U) : 0 ≤ x t ∧ 0 ≤ v t ∧
      x t ≤ k * (v t ^ 2 * (1 + x t) + x t ^ 2 + x t ^ 3) ∧
      v t ≤ k * (w t + v t * x t * (1 + x t) + v t ^ 3) := by
    have hqNonneg := hq₀ t ht.1.le
    have hyNonneg := hy₀ t ht.1.le
    obtain ⟨hqt, hyt⟩ := hScaled t ht
    exact ⟨by dsimp only [x]; positivity, by dsimp only [v]; positivity,
      normalizeBootstrapEstimates hk₀.le hm hb hd hLoss hqNonneg hyNonneg hqt hyt⟩
  intro t ht
  dsimp only
  obtain ⟨hx, hv, hEnergy⟩ := hBootstrap hU (continuousOn_const.mul hqCont)
    (continuousOn_const.mul hyCont) hwCont hxZero hvZero hw hProfile t ht
  exact closeBootstrapPrefix ht.1 hE hQ hK (le_max_left _ _) (le_max_right _ _)
    (hMFin t ht.2) (hPFin t ht.2) hAFin hRFin hDFin hB₁₀Fin hm hd₀ hγB₁₀ hx hv hEnergy

end YangMillsGlobal.Proofs

end
