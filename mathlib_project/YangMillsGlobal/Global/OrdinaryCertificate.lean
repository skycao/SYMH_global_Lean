module

public import YangMillsGlobal.Frozen.Initial.CovHolderNorm
public import YangMillsGlobal.Frozen.Initial.CovHolderNormCurv
public import YangMillsGlobal.Frozen.Analysis.IsContNegHolderOn
public import YangMillsGlobal.Frozen.Analysis.TendstoNegHolderUniformlyOn
public import YangMillsGlobal.Frozen.Section5.HiggsAct
public import YangMillsGlobal.Frozen.Section8.EnhancedDataDistance
public import YangMillsGlobal.Frozen.Section8.CutoffEnhancedAnsatz
public import YangMillsGlobal.Frozen.Section8.CutoffLinearSum
public import YangMillsGlobal.Frozen.Section8.MakeEnhancedData
public import YangMillsGlobal.Global.LifetimeBounds

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import YangMillsGlobal.LocalTheory.HorizonRestriction
import YangMillsGlobal.LocalTheory.LocalCutoffAnsatzSupport
import YangMillsGlobal.LocalTheory.SolutionNorms
import YangMillsGlobal.LocalTheory.WeightedSpaces
import YangMillsGlobal.Gauge.GaugeActionApproximation
import YangMillsGlobal.Stochastic.LinearObjectNegHolderSummation

/-! # Ordinary restart certificates and horizon restriction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology TensorProduct

namespace YangMillsGlobal

variable {n : ℕ} {𝔤 V : Type*}
  [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Conn" => OneFormVal 𝔤
local notation "Noise" => NoiseSpace 𝔤 V
local notation "Kernel" F => (ℝ → Torus2 → ℝ → Torus2 → F →L[ℝ] F)

/-- Internal (#100; horizon restriction).
A block below the floor is earlier than its lag threshold. -/
private theorem removedBlock_early {T : ℝ} (hT : 0 < T) (hT₁ : T ≤ 1 / 128)
    {j : ℕ} (hj : (2 : ℝ) ^ j ≤ lowDyadicScale T) :
    T < (1 / 16 : ℝ) / ((2 : ℝ) ^ j) ^ 2 := by
  have hN : 0 < ((2 : ℝ) ^ j) ^ 2 := by positivity
  have h32T : 0 < 32 * T := by positivity
  have hsq : ((32 * T) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = (32 * T)⁻¹ := by
    rw [← Real.rpow_mul_natCast h32T.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one]
  apply (lt_div_iff₀ hN).2
  calc
    T * ((2 : ℝ) ^ j) ^ 2 ≤ T * ((32 * T) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (hj.trans (isGreatest_lowDyadicScale hT hT₁).1.2) _) hT.le
    _ = 1 / 32 := by rw [hsq]; field_simp
    _ < 1 / 16 := by norm_num

/-- Internal (#100; horizon restriction).
The same noise and kernels give the same capped linear field on the shorter
closed slab. -/
theorem cutoffLinearSum_restrict_internal (S : YMHSetting n 𝔤 V)
    {T T' : ℝ} (hT' : 0 < T') (hTT' : T' ≤ T) (hT : T ≤ 1 / 128)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (q : Kernel Conn) (p : Kernel V)
    (w : ℝ → TestDual Noise) (m : ℕ) :
    EqOn (cutoffLinearSum T' χ ρ q p w m) (cutoffLinearSum T χ ρ q p w m) (Icc 0 T') := by
  intro t ht
  have htLong : t ∈ Icc (0 : ℝ) T := Icc_subset_Icc_right hTT' ht
  obtain ⟨hConn, hHiggs, _, _, _⟩ :=
    Proofs.cutoffEnhancedAnsatz_vanishesEarly S 0 T hχ ρ q p w m
  funext x
  unfold cutoffLinearSum linSum
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    obtain ⟨hjCap, hjFloor⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr
      ⟨hjCap, (lowDyadicScale_le_of_le hT' hTT' hT).trans hjFloor⟩
  · intro j hj hmissing
    obtain ⟨hjCap, hjFloor⟩ := Finset.mem_filter.mp hj
    have hj' : (2 : ℝ) ^ j < lowDyadicScale T' :=
      lt_of_not_ge fun h => hmissing (Finset.mem_filter.mpr ⟨hjCap, h⟩)
    have hEarly := ht.2.trans_lt (removedBlock_early hT' (hTT'.trans hT) hj'.le)
    have hc : cutoffLinearConn q χ ρ w m j t x = 0 :=
      congrFun (hConn j hjFloor t htLong hEarly) x
    have hh : cutoffLinearHiggs p χ ρ w m j t x = 0 :=
      congrFun (hHiggs j hjFloor t htLong hEarly) x
    simp [hc, hh]

/-- Internal (#100; horizon restriction).
The five fields in the cutoff ansatz agree on the shorter positive slab for
every block index. -/
theorem cutoffEnhancedAnsatz_restrict_internal (S : YMHSetting n 𝔤 V)
    (B : ℝ → Torus2 → Conn) {T T' : ℝ}
    (hT' : 0 < T') (hTT' : T' ≤ T) (hT : T ≤ 1 / 128)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (q : Kernel Conn) (p : Kernel V)
    (w : ℝ → TestDual Noise) (m : ℕ) :
    let A' := cutoffEnhancedAnsatz S B T' χ ρ q p w m
    let A := cutoffEnhancedAnsatz S B T χ ρ q p w m
    ∀ j, EqOn (A'.linear j) (A.linear j) (Ioc 0 T') ∧
      EqOn (A'.quadraticConn j) (A.quadraticConn j) (Ioc 0 T') ∧
      EqOn (A'.quadraticHiggsCurrent j) (A.quadraticHiggsCurrent j) (Ioc 0 T') ∧
      EqOn (A'.quadraticMixed j) (A.quadraticMixed j) (Ioc 0 T') := by
  dsimp only [cutoffEnhancedAnsatz, cutoffQuadraticConn, cutoffQuadraticHiggsCurrent,
    cutoffQuadraticMixed, EnhancedAnsatz.linear]
  intro j
  have hL := cutoffLinearSum_restrict_internal S hT' hTT' hT (ρ := ρ) hχ q p w m
  refine ⟨fun _ _ => rfl, ?_, ?_, ?_⟩
  all_goals
    intro t ht
    funext x
    apply dyadicDuhamel_congr_Ioo
    intro s hs
    rw [hL (show s ∈ Icc 0 T' from ⟨hs.1.le, hs.2.le.trans ht.2⟩)]

/-- Internal (#100; preparation). The fields kept fixed across restart horizons. -/
structure Prepared (S : YMHSetting n 𝔤 V) where
  Bplus : ℝ → Torus2 → Conn
  B : ℝ → Torus2 → Conn
  g : ℝ → Torus2 → S.G
  A₀ : TestDual Conn
  H₀ : TestDual V
  Hrough : TestDual V
  C : ℝ → Torus2 → Conn
  H : ℝ → Torus2 → V
  q : Kernel Conn
  p' : Kernel Conn
  p : Kernel V

/-- Internal (#100; certificate). Represented cutoff sums converge on the closed slab. -/
@[expose] def IsLinearLimit (ϰ T : ℝ) (χ ρ : ℝ → ℝ) (q : Kernel Conn) (p : Kernel V)
    (w : ℝ → TestDual Noise) (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) : Prop :=
  IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) U ∧ U 0 = 0 ∧
  IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) Z ∧ Z 0 = 0 ∧
  ∃ (A : ℕ → ℝ → TestDual Conn) (H : ℕ → ℝ → TestDual V),
    (∀ m, A m 0 = 0 ∧ H m 0 = 0 ∧
      IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) (A m) ∧
      IsContNegHolderOn (-kappaOf ϰ) (Icc 0 T) (H m) ∧
      ∀ t ∈ Ioc 0 T,
        IsRepresentedBy (A m t) (fun x => (cutoffLinearSum T χ ρ q p w m t x).fst) ∧
        IsRepresentedBy (H m t) (fun x => (cutoffLinearSum T χ ρ q p w m t x).snd)) ∧
    TendstoNegHolderUniformlyOn (-kappaOf ϰ) (Icc 0 T) A U atTop ∧
    TendstoNegHolderUniformlyOn (-kappaOf ϰ) (Icc 0 T) H Z atTop

/-- Internal (#100; certificate). The enhanced data of one cutoff on the given slab. -/
@[expose] noncomputable def dataAt (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) (m : ℕ) : EnhancedData 𝔤 V :=
  makeEnhancedData S d.B ϰ T (yKernel d.p' d.p) χ ρ m
    (cutoffEnhancedAnsatz S d.B T χ ρ d.q d.p w m)

/-- Internal (#100; certificate). The supremum of the sizes of the cutoff enhancements. -/
@[expose] noncomputable def sizeAt (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) : ℝ≥0∞ :=
  ⨆ m, enhancedDataSize S d.B ϰ T (dataAt S ϰ T χ ρ d w m)

/-- Internal (#100; certificate). The distance between two cutoff enhancements on the given slab. -/
@[expose] noncomputable def distanceAt (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) (mm : ℕ × ℕ) : ℝ≥0∞ :=
  enhancedDataDistance S d.B ϰ T
    (dataAt S ϰ T χ ρ d w mm.1) (dataAt S ϰ T χ ρ d w mm.2)

/-- Internal (#100; certificate). The three pathwise tests of the local event. -/
@[expose] def explicitLocalEvent (S : YMHSetting n 𝔤 V) (ϰ T : ℝ) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (w : ℝ → TestDual Noise) : Prop :=
  sizeAt S ϰ T χ ρ d w ≤ ENNReal.ofReal (T ^ (-lambda1Of ϰ)) ∧
  Tendsto (distanceAt S ϰ T χ ρ d w) atTop (𝓝 0) ∧
  ∃ U Z, IsLinearLimit ϰ T χ ρ d.q d.p w U Z

/-- Internal (#100; certificate). The running curvature test with fixed reference cap. -/
@[expose] noncomputable def linearConnTest (S : YMHSetting n 𝔤 V) (ϰ cap T : ℝ)
    (B : ℝ → Torus2 → Conn) (U : ℝ → TestDual Conn) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc 0 T, covHolderNormCurv S S.bracket (kappaOf ϰ) (-kappaOf ϰ)
    cap (fun s => B (t + s)) (U t)

/-- Internal (#100; certificate). The running Higgs propagation test with fixed reference cap. -/
@[expose] noncomputable def linearHiggsTest (S : YMHSetting n 𝔤 V) (ϰ cap T : ℝ)
    (B : ℝ → Torus2 → Conn) (Z : ℝ → TestDual V) : ℝ≥0∞ :=
  ⨆ t ∈ Ioc 0 T, covHolderNorm (higgsAct S) (kappaOf ϰ) (-kappaOf ϰ)
    cap (fun s => B (t + s)) (Z t)

/-- Internal (#100; certificate). The local event and the fixed-reference linear smallness test. -/
@[expose] def certifiedAt (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (cap T : ℝ≥0) (χ ρ : ℝ → ℝ)
    (d : Prepared S) (Bext : ℝ → Torus2 → Conn) (w : ℝ → TestDual Noise) : Prop :=
  explicitLocalEvent S ϰ T χ ρ d w ∧
    ∃ U Z, IsLinearLimit ϰ T χ ρ d.q d.p w U Z ∧
      max (linearConnTest S ϰ cap T Bext U) (linearHiggsTest S ϰ cap T Bext Z) ≤
        ENNReal.ofReal (((T : ℝ) ^ (-lambda1Of ϰ)) / 2)

/-- Internal (#100; certificate). The supremum of positive certified horizons bounded by the cap. -/
@[expose] noncomputable def ordinaryLifetime (S : YMHSetting n 𝔤 V) (ϰ : ℝ) (cap : ℝ≥0)
    (χ ρ : ℝ → ℝ) (d : Prepared S) (Bext : ℝ → Torus2 → Conn)
    (w : ℝ → TestDual Noise) : ℝ≥0 :=
  certifiedLifetime cap (fun T => {w' | certifiedAt S ϰ cap T χ ρ d Bext w'}) w

/-- Internal (#100; horizon restriction). Negative Hölder continuity restricts to a subset. -/
private theorem isContNegHolderOn_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} {I J : Set ℝ} {f : ℝ → TestDual E} (hIJ : I ⊆ J)
    (hf : IsContNegHolderOn α J f) : IsContNegHolderOn α I f :=
  ⟨fun t ht => hf.1 t (hIJ ht), fun t ht =>
    (hf.2 t (hIJ ht)).mono_left (nhdsWithin_mono t hIJ)⟩

/-- Internal (#100; horizon restriction).
Uniform negative Hölder convergence restricts to a subset. -/
private theorem tendstoNegHolderUniformlyOn_subset {ι E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} {I J : Set ℝ} {l : Filter ι}
    {f : ι → ℝ → TestDual E} {g : ℝ → TestDual E} (hIJ : I ⊆ J)
    (hf : TendstoNegHolderUniformlyOn α J f g l) :
    TendstoNegHolderUniformlyOn α I f g l :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
    (fun _ => zero_le) (fun _ => iSup₂_le fun t ht => le_iSup₂_of_le t (hIJ ht) le_rfl)

/-- Internal (#100; horizon restriction).
The original limit distributions and their approximants work on every prefix. -/
theorem isLinearLimit_restrict_internal (S : YMHSetting n 𝔤 V)
    {ϰ T T' : ℝ} (hT' : 0 < T') (hTT' : T' ≤ T) (hT : T ≤ 1 / 128)
    {χ ρ : ℝ → ℝ} (hχ : χ ∈ dyadicCutoffClass) (q : Kernel Conn) (p : Kernel V)
    {w : ℝ → TestDual Noise} {U : ℝ → TestDual Conn} {Z : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ q p w U Z) : IsLinearLimit ϰ T' χ ρ q p w U Z := by
  have hIcc : Icc (0 : ℝ) T' ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right hTT'
  rcases h with ⟨hU, hU0, hZ, hZ0, A, H, hRep, hA, hH⟩
  refine ⟨isContNegHolderOn_subset hIcc hU, hU0, isContNegHolderOn_subset hIcc hZ, hZ0,
    A, H, ?_, tendstoNegHolderUniformlyOn_subset hIcc hA,
    tendstoNegHolderUniformlyOn_subset hIcc hH⟩
  intro m
  obtain ⟨hA0, hH0, hAc, hHc, hrep⟩ := hRep m
  refine ⟨hA0, hH0, isContNegHolderOn_subset hIcc hAc, isContNegHolderOn_subset hIcc hHc, ?_⟩
  intro t ht
  have hL := cutoffLinearSum_restrict_internal S hT' hTT' hT (ρ := ρ) hχ q p w m
    (show t ∈ Icc 0 T' from ⟨ht.1.le, ht.2⟩)
  rw [hL]
  exact hrep t (Ioc_subset_Ioc_right hTT' ht)

/-- Internal (#100; horizon restriction).
A resonant sum is unchanged when the removed terms vanish. -/
theorem tsum_restrict_of_zero_internal {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {short long : Set ι} (hsub : short ⊆ long) (f : ι → E)
    (hzero : ∀ i ∈ long, i ∉ short → f i = 0) :
    (∑' i : short, f i) = ∑' i : long, f i := by
  classical
  rw [tsum_subtype, tsum_subtype]
  congr 1
  funext i
  by_cases hi : i ∈ short
  · simp [Set.indicator_of_mem hi, Set.indicator_of_mem (hsub hi)]
  · by_cases hj : i ∈ long
    · simp [Set.indicator_of_notMem hi, Set.indicator_of_mem hj, hzero i hj hi]
    · simp [Set.indicator_of_notMem hi, Set.indicator_of_notMem hj]

/-- Internal (#100; horizon restriction). Agreement of every enhancement entry on a slab. -/
private def EnhancedDataEqOn (I : Set ℝ) (D E : EnhancedData 𝔤 V) : Prop :=
  (∀ j, EqOn (D.ansatz.linearConn j) (E.ansatz.linearConn j) I) ∧
  (∀ j, EqOn (D.ansatz.linearHiggs j) (E.ansatz.linearHiggs j) I) ∧
  (∀ j, EqOn (D.ansatz.quadraticConn j) (E.ansatz.quadraticConn j) I) ∧
  (∀ j, EqOn (D.ansatz.quadraticHiggsCurrent j) (E.ansatz.quadraticHiggsCurrent j) I) ∧
  (∀ j, EqOn (D.ansatz.quadraticMixed j) (E.ansatz.quadraticMixed j) I) ∧
  EqOn D.derivative.connBracket E.derivative.connBracket I ∧
  EqOn D.derivative.higgsCurrentBracket E.derivative.higgsCurrentBracket I ∧
  EqOn D.derivative.mixedCurrent E.derivative.mixedCurrent I ∧
  EqOn D.derivative.connHiggs E.derivative.connHiggs I ∧
  EqOn D.derivative.higgsCurrentHiggs E.derivative.higgsCurrentHiggs I ∧
  EqOn D.derivative.divConnMixed E.derivative.divConnMixed I ∧
  (∀ i l, EqOn (D.paracontrolled i l) (E.paracontrolled i l) I) ∧
  EqOn D.powerTwo E.powerTwo I ∧ EqOn D.powerThree E.powerThree I

/-- Internal (#100; horizon restriction). A common summand may be evaluated on either slab. -/
private theorem tsum_eq_of_eqOn_and_zero {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {short long : Set ι} (hsub : short ⊆ long) (f' f : ι → E)
    (he : EqOn f' f short) (hz : ∀ v ∈ long, v ∉ short → f v = 0) :
    (∑' v : short, f' v) = ∑' v : long, f v :=
  (tsum_congr fun v : short => he v.property).trans
    (tsum_restrict_of_zero_internal hsub f hz)

/-- Internal (#100; horizon restriction). A capped sum ignores vanishing removed entries. -/
private theorem cappedSum_eq_of_zero {E : Type*} [AddCommMonoid E] {T T' : ℝ}
    (hFloor : lowDyadicScale T ≤ lowDyadicScale T') (m : ℕ) (f : ℕ → E)
    (hz : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → (2 : ℝ) ^ j < lowDyadicScale T' → f j = 0) :
    (∑ j ∈ (Finset.range (m + 1 + 1)).filter (fun j => lowDyadicScale T' ≤ (2 : ℝ) ^ j), f j) =
      ∑ j ∈ (Finset.range (m + 1 + 1)).filter (fun j => lowDyadicScale T ≤ (2 : ℝ) ^ j), f j := by
  apply Finset.sum_subset
  · intro j hj
    obtain ⟨hjRange, hjFloor⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjRange, hFloor.trans hjFloor⟩
  · intro j hj hmissing
    obtain ⟨hjRange, hjFloor⟩ := Finset.mem_filter.mp hj
    exact hz j hjFloor (lt_of_not_ge fun hh => hmissing (Finset.mem_filter.mpr ⟨hjRange, hh⟩))

/-- Internal (#100; horizon restriction). Lag support eliminates removed resonant pairs. -/
private theorem dataAt_eqOn (S : YMHSetting n 𝔤 V)
    {ϰ T T' : ℝ} {χ ρ : ℝ → ℝ} (d : Prepared S) (w : ℝ → TestDual Noise) (m : ℕ)
    (hT' : 0 < T') (hTT' : T' ≤ T) (hT : T ≤ 1 / 128) (hχ : χ ∈ dyadicCutoffClass) :
    EnhancedDataEqOn (Ioc 0 T') (dataAt S ϰ T' χ ρ d w m) (dataAt S ϰ T χ ρ d w m) := by
  classical
  let D := dataAt S ϰ T χ ρ d w m
  let D' := dataAt S ϰ T' χ ρ d w m
  let scale (j : ℕ) := (2 : ℝ) ^ j
  let res (s : ℝ) : Set (ℕ × ℕ) := {v |
    lowDyadicScale s ≤ scale v.1 ∧ lowDyadicScale s ≤ scale v.2 ∧
    ¬ scale v.1 ≤ (scale v.2) ^ (1 - thetaOf ϰ) ∧
    ¬ scale v.2 ≤ (scale v.1) ^ (1 - thetaOf ϰ)}
  have hFloor := lowDyadicScale_le_of_le hT' hTT' hT
  have hRes : res T' ⊆ res T := fun _ hv =>
    ⟨hFloor.trans hv.1, hFloor.trans hv.2.1, hv.2.2⟩
  have hMissing (v : ℕ × ℕ) (hv : v ∈ res T) (hmissing : v ∉ res T') :
      scale v.1 < lowDyadicScale T' ∨ scale v.2 < lowDyadicScale T' := by
    by_contra! h
    exact hmissing ⟨h.1, h.2, hv.2.2⟩
  have hEarly := Proofs.cutoffEnhancedAnsatz_vanishesEarly S d.B T hχ ρ d.q d.p w m
  have hzTime {j t} (ht : t ∈ Ioc (0 : ℝ) T') (hj : scale j < lowDyadicScale T') :
      t < (1 / 16 : ℝ) / (scale j) ^ 2 :=
    ht.2.trans_lt (removedBlock_early hT' (hTT'.trans hT) hj.le)
  have hzConn {j t} (ht : t ∈ Ioc (0 : ℝ) T') (hj : lowDyadicScale T ≤ scale j)
      (hj' : scale j < lowDyadicScale T') : D.ansatz.linearConn j t = 0 := by
    change (if j ≤ m + 1 then cutoffLinearConn d.q χ ρ w m j else 0) t = 0
    split
    · exact hEarly.1 j hj t ⟨ht.1.le, ht.2.trans hTT'⟩ (hzTime ht hj')
    · rfl
  have hzHiggs {j t} (ht : t ∈ Ioc (0 : ℝ) T') (hj : lowDyadicScale T ≤ scale j)
      (hj' : scale j < lowDyadicScale T') : D.ansatz.linearHiggs j t = 0 := by
    change (if j ≤ m + 1 then cutoffLinearHiggs d.p χ ρ w m j else 0) t = 0
    split
    · exact hEarly.2.1 j hj t ⟨ht.1.le, ht.2.trans hTT'⟩ (hzTime ht hj')
    · rfl
  have hG : EqOn (linSum T' (m + 1) D'.ansatz.linear)
      (linSum T (m + 1) D.ansatz.linear) (Ioc 0 T') := by
    change EqOn (linSum T' (m + 1) (makeEnhancedData S d.B ϰ T' _ χ ρ m _).ansatz.linear)
      (linSum T (m + 1) (makeEnhancedData S d.B ϰ T _ χ ρ m _).ansatz.linear) _
    rw [Proofs.localAssembly_cappedLinear_eq S d.B ϰ T' χ ρ d.q d.p' d.p w m,
      Proofs.localAssembly_cappedLinear_eq S d.B ϰ T χ ρ d.q d.p' d.p w m]
    exact fun t ht => cutoffLinearSum_restrict_internal S hT' hTT' hT hχ d.q d.p w m
      ⟨ht.1.le, ht.2⟩
  have hA := cutoffEnhancedAnsatz_restrict_internal S d.B hT' hTT' hT
    (ρ := ρ) hχ d.q d.p w m
  have hzQ {t} (ht : t ∈ Ioc (0 : ℝ) T') (j) (hj : lowDyadicScale T ≤ scale j)
      (hj' : scale j < lowDyadicScale T') :=
    And.intro (hEarly.2.2.1 j hj t ⟨ht.1.le, ht.2.trans hTT'⟩ (hzTime ht hj'))
      (And.intro (hEarly.2.2.2.1 j hj t ⟨ht.1.le, ht.2.trans hTT'⟩ (hzTime ht hj'))
        (hEarly.2.2.2.2 j hj t ⟨ht.1.le, ht.2.trans hTT'⟩ (hzTime ht hj')))
  have hBracket (t : ℝ) (ht : t ∈ Ioc 0 T') (x : Torus2) (i l : Fin 2)
      (Q' Q : ℕ → ℝ → Torus2 → Conn)
      (he : ∀ j, Q' j t = Q j t)
      (hz : ∀ j, lowDyadicScale T ≤ scale j → scale j < lowDyadicScale T' → Q j t = 0) :
      let term (Q : ℕ → ℝ → Torus2 → Conn) (v : ℕ × ℕ) :=
        let dc k j := covD (oneFormAct S.bracket) (d.B t) k (D.ansatz.linearConn j t) x
        S.bracket (Q v.1 t x l) (dc l v.2 i - dc i v.2 l) +
          S.bracket (Q v.1 t x i) (dc l v.2 l)
      (∑' v : res T', term Q' v) = ∑' v : res T, term Q v := by
    intro term
    refine tsum_eq_of_eqOn_and_zero hRes (term Q') (term Q) (fun v _ => ?_) fun v hv hv' => ?_
    · dsimp only [term]
      rw [he v.1]
    · rcases hMissing v hv hv' with hv' | hv'
      · simp [term, hz v.1 hv.1 hv']
      · simp [term, hzConn ht hv.2.1 hv', covD, torusPartial]
  have hCurrent (t : ℝ) (ht : t ∈ Ioc 0 T') (x : Torus2) (i : Fin 2)
      (Q' Q : ℕ → ℝ → Torus2 → Conn)
      (he : ∀ j, Q' j t = Q j t)
      (hz : ∀ j, lowDyadicScale T ≤ scale j → scale j < lowDyadicScale T' → Q j t = 0) :
      let term (Q : ℕ → ℝ → Torus2 → Conn) (v : ℕ × ℕ) :=
        S.ρStar (Q v.1 t x i)
          (covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (d.B t) i
            (D.ansatz.linearHiggs v.2 t) x)
      (∑' v : res T', term Q' v) = ∑' v : res T, term Q v := by
    intro term
    refine tsum_eq_of_eqOn_and_zero hRes (term Q') (term Q) (fun v _ => ?_) fun v hv hv' => ?_
    · dsimp only [term]
      rw [he v.1]
    · rcases hMissing v hv hv' with hv' | hv'
      · simp [term, hz v.1 hv.1 hv']
      · simp [term, hzHiggs ht hv.2.1 hv', covD, torusPartial]
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun j => (hA j).2.1,
    fun j => (hA j).2.2.1, fun j => (hA j).2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (intro i l t ht; funext x) | (intro t ht; funext x)
  · have hc i := cappedSum_eq_of_zero hFloor m (fun j => D.ansatz.linearConn j t x i)
      fun j hj hj' => by simp [hzConn ht hj hj']
    dsimp only [dataAt, makeEnhancedData, EnhancedData.derivative, EnhancedDerivative.connBracket]
    congr 2
    · funext i
      congr 1
      exact Finset.sum_congr rfl fun l _ =>
        hBracket t ht x i l D'.ansatz.quadraticConn D.ansatz.quadraticConn
          (fun j => (hA j).2.1 ht) (fun j hj hj' => (hzQ ht j hj hj').1)
    · congr 1
      funext i
      exact congrArg (casimirGG S (stdOrthonormalBasis ℝ 𝔤)) (hc i)
  · dsimp only [dataAt, makeEnhancedData, EnhancedData.derivative,
      EnhancedDerivative.higgsCurrentBracket]
    congr 1
    funext i
    congr 1
    exact Finset.sum_congr rfl fun l _ =>
      hBracket t ht x i l D'.ansatz.quadraticHiggsCurrent D.ansatz.quadraticHiggsCurrent
        (fun j => (hA j).2.2.1 ht) (fun j hj hj' => (hzQ ht j hj hj').2.1)
  · have hc i := cappedSum_eq_of_zero hFloor m (fun j => D.ansatz.linearConn j t x i)
      fun j hj hj' => by simp [hzConn ht hj hj']
    let term (Q : ℕ → ℝ → Torus2 → V) (i : Fin 2) (v : ℕ × ℕ) :=
      bil S (Q v.1 t x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (d.B t) i
        (D.ansatz.linearHiggs v.2 t) x)
    dsimp only [dataAt, makeEnhancedData, EnhancedData.derivative, EnhancedDerivative.mixedCurrent]
    congr 1
    funext i
    congr 1
    · refine tsum_eq_of_eqOn_and_zero hRes (term D'.ansatz.quadraticMixed i)
        (term D.ansatz.quadraticMixed i) (fun v _ => ?_) fun v hv hv' => ?_
      · have he : D'.ansatz.quadraticMixed v.1 t = D.ansatz.quadraticMixed v.1 t :=
          (hA v.1).2.2.2 ht
        simp only [term, he]
      · rcases hMissing v hv hv' with hv' | hv'
        · have hz : D.ansatz.quadraticMixed v.1 t = 0 := (hzQ ht v.1 hv.1 hv').2.2
          simp [term, hz, TensorProduct.zero_tmul]
        · simp [term, hzHiggs ht hv.2.1 hv', covD, torusPartial, TensorProduct.tmul_zero]
    · exact congrArg (fun a =>
        ((sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ + cRho ρ ((2 : ℝ) ^ m)⁻¹) / 2) •
          casimirGV S (stdOrthonormalBasis ℝ V) a) (hc i)
  · dsimp only [dataAt, makeEnhancedData, EnhancedData.derivative, EnhancedDerivative.connHiggs]
    exact Finset.sum_congr rfl fun i _ =>
      hCurrent t ht x i D'.ansatz.quadraticConn D.ansatz.quadraticConn
        (fun j => (hA j).2.1 ht) (fun j hj hj' => (hzQ ht j hj hj').1)
  · have hh := cappedSum_eq_of_zero hFloor m (fun j => D.ansatz.linearHiggs j t x)
      fun j hj hj' => by simp [hzHiggs ht hj hj']
    dsimp only [dataAt, makeEnhancedData, EnhancedData.derivative,
      EnhancedDerivative.higgsCurrentHiggs]
    congr 1
    · exact Finset.sum_congr rfl fun i _ =>
        hCurrent t ht x i D'.ansatz.quadraticHiggsCurrent D.ansatz.quadraticHiggsCurrent
          (fun j => (hA j).2.2.1 ht) (fun j hj hj' => (hzQ ht j hj hj').2.1)
    · exact congrArg (fun a =>
        ((sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ + cRho ρ ((2 : ℝ) ^ m)⁻¹) / 2) •
          casimirVG S (stdOrthonormalBasis ℝ 𝔤) a) hh
  · let term (Q : ℕ → ℝ → Torus2 → V) (i : Fin 2) (v : ℕ × ℕ) :=
      S.ρStar (covD (oneFormAct S.bracket) (d.B t) i (D.ansatz.linearConn v.1 t) x i)
        (Q v.2 t x)
    dsimp only [dataAt, makeEnhancedData, EnhancedData.derivative, EnhancedDerivative.divConnMixed]
    apply Finset.sum_congr rfl
    intro i _
    refine tsum_eq_of_eqOn_and_zero hRes (term D'.ansatz.quadraticMixed i)
      (term D.ansatz.quadraticMixed i) (fun v _ => ?_) fun v hv hv' => ?_
    · have he : D'.ansatz.quadraticMixed v.2 t = D.ansatz.quadraticMixed v.2 t :=
        (hA v.2).2.2.2 ht
      simp only [term, he]
    · rcases hMissing v hv hv' with hv' | hv'
      · simp [term, hzConn ht hv.1 hv', covD, torusPartial]
      · have hz : D.ansatz.quadraticMixed v.2 t = 0 := (hzQ ht v.2 hv.2.1 hv').2.2
        simp [term, hz]
  · let term (G : ℝ → Torus2 → Noise) (v : ℕ × ℕ) :=
      covD (yAct S) (d.B t) i (dyadicDuhamel (yKernel d.p' d.p) χ (scale v.1) G t) x ⊗ₜ[ℝ]
        covD (yAct S) (d.B t) l (D.ansatz.linear v.2 t) x
    change (∑' v : res T', term (linSum T' (m + 1) D'.ansatz.linear) v) - _ =
      (∑' v : res T, term (linSum T (m + 1) D.ansatz.linear) v) - _
    congr 1
    refine tsum_eq_of_eqOn_and_zero hRes (term _) (term _) (fun v _ => ?_) fun v hv hv' => ?_
    · have he : dyadicDuhamel (yKernel d.p' d.p) χ (scale v.1)
          (linSum T' (m + 1) D'.ansatz.linear) t =
        dyadicDuhamel (yKernel d.p' d.p) χ (scale v.1) (linSum T (m + 1) D.ansatz.linear) t :=
        funext (dyadicDuhamel_congr_Ioo _ _ _ fun s hs => hG ⟨hs.1, hs.2.le.trans ht.2⟩)
      dsimp only [term]
      rw [he]
    · rcases hMissing v hv hv' with hv' | hv'
      · have hz : dyadicDuhamel (yKernel d.p' d.p) χ (scale v.1)
            (linSum T (m + 1) D.ansatz.linear) t = 0 :=
          funext (dyadicDuhamel_eq_zero_of_le hχ _ _ _
            (by simpa only [div_div] using (hzTime ht hv').le))
        simp [term, hz, covD, torusPartial, TensorProduct.zero_tmul]
      · have hz : D.ansatz.linear v.2 t = 0 := by
          funext y
          simp [EnhancedAnsatz.linear, hzConn ht hv.2.1 hv', hzHiggs ht hv.2.1 hv']
        simp [term, hz, covD, torusPartial, TensorProduct.tmul_zero]
  · let term (u : Noise) := u ⊗ₜ[ℝ] u - sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ • noiseCovarianceTensor 𝔤 V
    exact congrArg term (congrFun (hG ht) x)
  · let term (u : Noise) :=
      let e := stdOrthonormalBasis ℝ Noise
      (u ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] u - sigmaSq ρ ((2 : ℝ) ^ m)⁻¹ •
        ∑ a, ((e a ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] u + (e a ⊗ₜ[ℝ] u) ⊗ₜ[ℝ] e a +
          (u ⊗ₜ[ℝ] e a) ⊗ₜ[ℝ] e a)
    exact congrArg term (congrFun (hG ht) x)

section NormRestriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E}

/-- Internal (#100; horizon restriction). The negative temporal norm restricts its guards. -/
private theorem timeReg_restrict {T T' a : ℝ} (ha : a < 0) (hT : T' ≤ T)
    (r : ℝ≥0∞) (f : ℝ → Torus2 → E) :
    timeRegLrENorm T' a r f ≤ timeRegLrENorm T a r f := by
  classical
  simp only [timeRegLrENorm, ite_eq_left ha]
  by_cases h : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T)
  · have hsub : Ioc (0 : ℝ) T' ⊆ Ioc 0 T := Ioc_subset_Ioc_right hT
    have h' : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioc 0 T')).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T') :=
      ⟨h.1.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ hsub) le_rfl),
        h.2.mono fun _ hx => hx.mono_set hsub⟩
    rw [ite_eq_left h, ite_eq_left h']
    exact timeHolderLrENorm_restrict_le hT _ _ _
  · rw [ite_eq_right h]
    exact le_top

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; horizon restriction). The modified block norm only sees its positive slab. -/
private theorem modSolBlockNorm_congr {B : ℝ → Torus2 → OneFormVal 𝔤}
    {ϰ T α M : ℝ} (hα : α < 0)
    {f g : ℝ → Torus2 → E} (h : EqOn f g (Ioc 0 T)) :
    modSolBlockNorm act B ϰ T α M f = modSolBlockNorm act B ϰ T α M g := by
  rw [modSolBlockNorm, modSolBlockNorm, solBlockNorm_congr_Ioc (act := act) (B := B) _ _ _ h]
  congr 1
  refine iSup_congr fun a => iSup_congr fun ha => iSup_congr fun m => ?_
  congr 2
  apply List.map_congr_left
  intro w _
  exact timeRegLrENorm_congr_of_neg _ (by linarith [ha.2])
    (spaceTimeDerivativeWord_congr_Ioc (act := act) (B := B) h w)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; horizon restriction). Sequence solution norms only see their slab. -/
private theorem solNorm_congr {B : ℝ → Torus2 → OneFormVal 𝔤}
    {T α η : ℝ} {f g : ℕ → ℝ → Torus2 → E}
    (he : ∀ j, EqOn (f j) (g j) (Ioc 0 T)) :
    solNorm act B T α η f = solNorm act B T α η g :=
  iSup_congr fun j => iSup_congr fun _ => solBlockNorm_congr_Ioc (act := act) (B := B) _ _ _ (he j)

end NormRestriction

/-- Internal (#100; horizon restriction). Fixed-horizon sizes respect slice agreement. -/
private theorem enhancedSize_congr (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → Conn)
    {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ) (hθ : 0 < thetaOf ϰ)
    {D E : EnhancedData 𝔤 V} (h : EnhancedDataEqOn (Ioc 0 T) D E) :
    enhancedDataSize S B ϰ T D = enhancedDataSize S B ϰ T E := by
  rcases h with ⟨hc, hh, hqc, hqh, hqm, hdc, hdh, hdm, hch, hhh, hdiv, hp, h₂, h₃⟩
  have hLinear j : EqOn (D.ansatz.linear j) (E.ansatz.linear j) (Ioc 0 T) := by
    intro t ht
    funext x
    simp only [EnhancedAnsatz.linear, hc j ht, hh j ht]
  have hlin : modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) D.ansatz.linear =
      modSolNorm (yAct S) B ϰ T (-kappaOf ϰ) E.ansatz.linear :=
    iSup_congr fun j => iSup_congr fun _ => modSolBlockNorm_congr (neg_lt_zero.mpr hκ) (hLinear j)
  have hpara i l := timeRegLrENorm_congr_of_neg (ENNReal.ofReal (rOf ϰ))
    (neg_lt_zero.mpr hθ) (hp i l)
  dsimp only [enhancedDataSize]
  simp only [hlin, solNorm_congr hqc, solNorm_congr hqh, solNorm_congr hqm,
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) hdc,
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) hdh,
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) hdm,
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) hch,
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) hhh,
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hθ) hdiv,
    timeRegLrENorm_congr_of_neg _ (neg_lt_zero.mpr hκ) h₂,
    timeRegLrENorm_congr_of_neg _ (show -3 * kappaOf ϰ / 2 < 0 by linarith) h₃, hpara]

/-- Internal (#100; horizon restriction). Restrict all the size terms for fixed fields. -/
private theorem enhancedSize_restrict (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → Conn)
    {ϰ T T' : ℝ} (hκ : 0 < kappaOf ϰ) (hθ : 0 < thetaOf ϰ)
    (hT' : 0 < T') (hTT' : T' ≤ T) (hT : T ≤ 1 / 128) (D : EnhancedData 𝔤 V) :
    enhancedDataSize S B ϰ T' D ≤ enhancedDataSize S B ϰ T D := by
  dsimp only [enhancedDataSize]
  have hκ' : -kappaOf ϰ < 0 := neg_lt_zero.mpr hκ
  have hθ' : -thetaOf ϰ < 0 := neg_lt_zero.mpr hθ
  have hκ'' : -(3 * kappaOf ϰ) / 2 < 0 := by linarith
  repeat' first
    | exact modSolNorm_restrict_le hκ' hT' hTT' hT _
    | exact solNorm_restrict_le hT' hTT' hT _ _ _
    | exact timeReg_restrict hθ' hTT' _ _
    | exact timeReg_restrict hκ' hTT' _ _
    | exact timeReg_restrict hκ'' hTT' _ _
    | apply add_le_add
    | apply ENNReal.rpow_le_rpow (z := _) <;> try norm_num

/-- Internal (#100; horizon restriction). Field-wise subtraction in the frozen distance. -/
private def enhancedSub (D E : EnhancedData 𝔤 V) : EnhancedData 𝔤 V :=
  { ansatz :=
      { linearConn := D.ansatz.linearConn - E.ansatz.linearConn
        linearHiggs := D.ansatz.linearHiggs - E.ansatz.linearHiggs
        quadraticConn := D.ansatz.quadraticConn - E.ansatz.quadraticConn
        quadraticHiggsCurrent := D.ansatz.quadraticHiggsCurrent - E.ansatz.quadraticHiggsCurrent
        quadraticMixed := D.ansatz.quadraticMixed - E.ansatz.quadraticMixed }
    derivative :=
      { connBracket := D.derivative.connBracket - E.derivative.connBracket
        higgsCurrentBracket := D.derivative.higgsCurrentBracket - E.derivative.higgsCurrentBracket
        mixedCurrent := D.derivative.mixedCurrent - E.derivative.mixedCurrent
        connHiggs := D.derivative.connHiggs - E.derivative.connHiggs
        higgsCurrentHiggs := D.derivative.higgsCurrentHiggs - E.derivative.higgsCurrentHiggs
        divConnMixed := D.derivative.divConnMixed - E.derivative.divConnMixed }
    paracontrolled := D.paracontrolled - E.paracontrolled
    powerTwo := D.powerTwo - E.powerTwo
    powerThree := D.powerThree - E.powerThree }

/-- Internal (#100; horizon restriction). Subtract pointwise on the common slab. -/
private theorem eqOn_sub {E : Type*} [Sub E] {I : Set ℝ} {f g f' g' : ℝ → E}
    (hf : EqOn f f' I) (hg : EqOn g g' I) : EqOn (f - g) (f' - g') I :=
  fun _ ht => congrArg₂ (· - ·) (hf ht) (hg ht)

omit [FiniteDimensional ℝ 𝔤] [FiniteDimensional ℝ V] in
/-- Internal (#100; horizon restriction). The field differences agree on the common slab. -/
private theorem enhancedSub_eqOn {I : Set ℝ} {D D' E E' : EnhancedData 𝔤 V}
    (hD : EnhancedDataEqOn I D D') (hE : EnhancedDataEqOn I E E') :
    EnhancedDataEqOn I (enhancedSub D E) (enhancedSub D' E') := by
  rcases hD with ⟨d₁, d₂, d₃, d₄, d₅, d₆, d₇, d₈, d₉, d₁₀, d₁₁, d₁₂, d₁₃, d₁₄⟩
  rcases hE with ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, e₁₁, e₁₂, e₁₃, e₁₄⟩
  exact ⟨fun j => eqOn_sub (d₁ j) (e₁ j), fun j => eqOn_sub (d₂ j) (e₂ j),
    fun j => eqOn_sub (d₃ j) (e₃ j), fun j => eqOn_sub (d₄ j) (e₄ j),
    fun j => eqOn_sub (d₅ j) (e₅ j), eqOn_sub d₆ e₆, eqOn_sub d₇ e₇, eqOn_sub d₈ e₈,
    eqOn_sub d₉ e₉, eqOn_sub d₁₀ e₁₀, eqOn_sub d₁₁ e₁₁, fun i l => eqOn_sub (d₁₂ i l) (e₁₂ i l),
    eqOn_sub d₁₃ e₁₃, eqOn_sub d₁₄ e₁₄⟩

/-- Internal (#100; horizon restriction).
Enhanced-data comparison for a fixed preparation and noise path. -/
@[expose] def enhancedData_size_distance_restrict_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {ϰ T T' : ℝ} {χ ρ : ℝ → ℝ} (d : Prepared S) (w : ℝ → TestDual Noise),
    0 < kappaOf ϰ → 0 < thetaOf ϰ →
    0 < T' → T' ≤ T → T ≤ 1 / 128 → χ ∈ dyadicCutoffClass →
    (∀ m, enhancedDataSize S d.B ϰ T' (dataAt S ϰ T' χ ρ d w m) ≤
      enhancedDataSize S d.B ϰ T (dataAt S ϰ T χ ρ d w m)) ∧
    (∀ mm, distanceAt S ϰ T' χ ρ d w mm ≤ distanceAt S ϰ T χ ρ d w mm)

/-- Internal (#100; horizon restriction). Both enhanced size and distance decrease. -/
theorem enhancedData_size_distance_restrict_internal_thm (S : YMHSetting n 𝔤 V) :
    enhancedData_size_distance_restrict_internal S := by
  intro ϰ T T' χ ρ d w hκ hθ hT' hTT' hT hχ
  have hfields m := dataAt_eqOn S d w m hT' hTT' hT hχ (ϰ := ϰ) (ρ := ρ)
  constructor
  · intro m
    rw [enhancedSize_congr S d.B hκ hθ (hfields m)]
    exact enhancedSize_restrict S d.B hκ hθ hT' hTT' hT _
  · intro mm
    change enhancedDataSize S d.B ϰ T'
        (enhancedSub (dataAt S ϰ T' χ ρ d w mm.1) (dataAt S ϰ T' χ ρ d w mm.2)) ≤
      enhancedDataSize S d.B ϰ T
        (enhancedSub (dataAt S ϰ T χ ρ d w mm.1) (dataAt S ϰ T χ ρ d w mm.2))
    rw [enhancedSize_congr S d.B hκ hθ (enhancedSub_eqOn (hfields mm.1) (hfields mm.2))]
    exact enhancedSize_restrict S d.B hκ hθ hT' hTT' hT _

/-- Internal (#100; horizon restriction). Restriction of the fixed-reference linear tests. -/
theorem linearTests_restrict_internal (S : YMHSetting n 𝔤 V) {ϰ cap T T' : ℝ}
    (hTT' : T' ≤ T) (B : ℝ → Torus2 → Conn) (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V) :
    max (linearConnTest S ϰ cap T' B U) (linearHiggsTest S ϰ cap T' B Z) ≤
      max (linearConnTest S ϰ cap T B U) (linearHiggsTest S ϰ cap T B Z) := by
  apply max_le_max
  · exact iSup₂_le fun t ht => le_iSup₂_of_le t (Ioc_subset_Ioc_right hTT' ht) le_rfl
  · exact iSup₂_le fun t ht => le_iSup₂_of_le t (Ioc_subset_Ioc_right hTT' ht) le_rfl

/-- Internal (#100; horizon restriction).
Downward closure of the certificate from the enhanced-data comparison. -/
theorem certifiedAt_downward_of_data_restrict_internal (S : YMHSetting n 𝔤 V)
    (hData : enhancedData_size_distance_restrict_internal S)
    {ϰ : ℝ} {cap T T' : ℝ≥0} {χ ρ : ℝ → ℝ} (d : Prepared S)
    (Bext : ℝ → Torus2 → Conn) (w : ℝ → TestDual Noise)
    (hκ : 0 < kappaOf ϰ) (hθ : 0 < thetaOf ϰ)
    (hT' : 0 < T') (hTT' : T' ≤ T) (hTcap : T ≤ cap) (hcap : (cap : ℝ) ≤ 1 / 128)
    (hχ : χ ∈ dyadicCutoffClass) (h : certifiedAt S ϰ cap T χ ρ d Bext w) :
    certifiedAt S ϰ cap T' χ ρ d Bext w := by
  have hPos := NNReal.coe_pos.mpr hT'
  have hLe := NNReal.coe_le_coe.mpr hTT'
  have hShort := (NNReal.coe_le_coe.mpr hTcap).trans hcap
  have hBound : (T : ℝ) ^ (-lambda1Of ϰ) ≤ (T' : ℝ) ^ (-lambda1Of ϰ) :=
    Real.rpow_le_rpow_of_nonpos hPos hLe (neg_nonpos.mpr (sq_nonneg ϰ))
  obtain ⟨hSize, hDist⟩ := hData d w hκ hθ hPos hLe hShort hχ
  obtain ⟨⟨hs, hd, _⟩, U, Z, hL, hTest⟩ := h
  have hL' := isLinearLimit_restrict_internal S hPos hLe hShort hχ d.q d.p hL
  refine ⟨⟨?_, ?_, U, Z, hL'⟩, U, Z, hL', ?_⟩
  · exact (iSup_mono hSize).trans (hs.trans (ENNReal.ofReal_le_ofReal hBound))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ => zero_le) hDist
  · exact (linearTests_restrict_internal S hLe Bext U Z).trans
      (hTest.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hBound (by norm_num))))

/-- Internal (#100; endpoint). Suprema converge from below when each entry converges. -/
private theorem tendsto_iSup_of_eventually_le {ι α : Type*} {l : Filter α}
    {f : ι → α → ℝ≥0∞} {a : ι → ℝ≥0∞}
    (hf : ∀ i, Tendsto (f i) l (𝓝 (a i)))
    (hupper : ∀ᶠ s in l, (⨆ i, f i s) ≤ ⨆ i, a i) :
    Tendsto (fun s => ⨆ i, f i s) l (𝓝 (⨆ i, a i)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => hupper.mono fun _ hs => hs.trans_lt hb⟩
  obtain ⟨i, hi⟩ := lt_iSup_iff.mp hb
  exact ((tendsto_order.1 (hf i)).1 b hi).mono fun s hs => hs.trans_le (le_iSup (f · s) i)

/-- Internal (#100; endpoint). A running supremum exhausts its closed right endpoint. -/
private theorem runningSup_tendsto_left {T : ℝ} {P : ℝ → Prop} (g : ℝ → ℝ≥0∞)
    (hP : ∀ᶠ t in 𝓝[<] T, P t)
    (hclosed : ∀ C, (∀ᶠ t in 𝓝[<] T, g t ≤ C) → g T ≤ C) :
    Tendsto (fun s => ⨆ t ∈ {t | P t ∧ t ≤ s}, g t) (𝓝[<] T)
      (𝓝 (⨆ t ∈ {t | P t ∧ t ≤ T}, g t)) := by
  let F (s : ℝ) := ⨆ t ∈ {t | P t ∧ t ≤ s}, g t
  let L := ⨆ t ∈ {t | P t ∧ t < T}, g t
  have hL : F T ≤ L := by
    refine iSup₂_le fun t ht => ?_
    rcases lt_or_eq_of_le ht.2 with h | h
    · exact le_iSup₂_of_le t ⟨ht.1, h⟩ le_rfl
    · rw [h]
      apply hclosed
      filter_upwards [hP, self_mem_nhdsWithin] with t htP (ht : t < T)
      exact le_iSup₂_of_le t ⟨htP, ht⟩ le_rfl
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨t, ht⟩ := lt_iSup_iff.mp (hb.trans_le hL)
    obtain ⟨htP, htT⟩ := lt_iSup_iff.mp ht
    filter_upwards [Ioo_mem_nhdsLT htP.2] with s hs
    exact htT.trans_le (le_iSup₂_of_le t ⟨htP.1, hs.1.le⟩ le_rfl)
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
    exact (iSup₂_le fun t ht => le_iSup₂_of_le t ⟨ht.1, ht.2.trans hs.le⟩ le_rfl).trans_lt hb

/-- Internal (#100; endpoint). The lower dyadic index is locally constant from the left. -/
private theorem lowDyadicScale_eventuallyEq_left {T : ℝ} (hT : 0 < T) (hCap : T ≤ 1 / 128) :
    (fun s => lowDyadicScale s) =ᶠ[𝓝[<] T] fun _ => lowDyadicScale T := by
  obtain ⟨k, hk⟩ := exists_lowDyadicScale_eq_two_pow hT hCap
  let b (s : ℝ) := (32 * s) ^ (-(1 / 2 : ℝ))
  have hnext : b T < (2 : ℝ) ^ (k + 1) := by
    apply lt_of_not_ge
    intro hh
    have hle := (isGreatest_lowDyadicScale hT hCap).2 ⟨⟨k + 1, rfl⟩, hh⟩
    rw [hk] at hle
    exact (not_le_of_gt (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (Nat.lt_succ_self k))) hle
  have hc : ContinuousAt b T := by
    apply (Real.continuousAt_rpow_const (32 * T) _ (Or.inl (by positivity))).comp
    exact (continuous_const.mul continuous_id).continuousAt
  filter_upwards [(hc.eventually_lt continuousAt_const hnext).filter_mono nhdsWithin_le_nhds,
    Ioo_mem_nhdsLT hT] with s hs hst
  obtain ⟨j, hj⟩ := exists_lowDyadicScale_eq_two_pow hst.1 (hst.2.le.trans hCap)
  have hlim : (2 : ℝ) ^ j < (2 : ℝ) ^ (k + 1) := by
    rw [← hj]
    exact (isGreatest_lowDyadicScale hst.1 (hst.2.le.trans hCap)).1.2.trans_lt hs
  have hjk : j ≤ k :=
    Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hlim)
  refine le_antisymm ?_ (lowDyadicScale_le_of_le hst.1 hst.2.le hCap)
  rw [hj, hk]
  exact pow_le_pow_right₀ (by norm_num) hjk

section TemporalEndpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Internal (#100; endpoint). Fatou's lemma exhausts both parts of the temporal Hölder norm. -/
private theorem timeHolder_tendsto_left {T : ℝ} (hT : 0 < T) (γ : ℝ) (r : ℝ≥0∞)
    (g : ℝ → Torus2 → E) (hg : ∀ t, AEStronglyMeasurable (g t) volume)
    (hc : ∀ᵐ x ∂(volume : Measure Torus2), ContinuousOn (fun t => g t x) (Icc 0 T)) :
    Tendsto (fun s => timeHolderLrENorm s γ r g) (𝓝[<] T)
      (𝓝 (timeHolderLrENorm T γ r g)) := by
  have hpoint : ∀ᵐ x ∂(volume : Measure Torus2),
      Tendsto (fun t => g t x) (𝓝[<] T) (𝓝 (g T x)) := by
    filter_upwards [hc] with x hx
    refine (hx T ⟨hT.le, le_rfl⟩).mono_left (nhdsWithin_le_of_mem ?_)
    filter_upwards [Ioo_mem_nhdsLT hT] with t ht using ⟨ht.1.le, ht.2.le⟩
  have hsup : Tendsto (fun s => ⨆ t ∈ Icc 0 s, eLpNorm (g t) r volume) (𝓝[<] T)
      (𝓝 (⨆ t ∈ Icc 0 T, eLpNorm (g t) r volume)) := by
    apply runningSup_tendsto_left (P := fun t => 0 ≤ t)
    · filter_upwards [Ioo_mem_nhdsLT hT] with _ h using h.1.le
    · intro C hC
      exact Lp.eLpNorm_le_of_ae_tendsto hC hg (hg T) hpoint
  let q (s t : ℝ) := eLpNorm (g t - g s) r volume / ENNReal.ofReal ((t - s) ^ γ)
  let F (u : ℝ) := ⨆ s : Icc (0 : ℝ) T, ⨆ t ∈ Ioc (s : ℝ) u, q s t
  have hF : Tendsto F (𝓝[<] T) (𝓝 (F T)) := by
    refine tendsto_iSup_of_eventually_le (fun s => ?_) ?_
    · rcases lt_or_eq_of_le s.property.2 with hs | hs
      · apply runningSup_tendsto_left (P := fun t => (s : ℝ) < t)
        · filter_upwards [Ioo_mem_nhdsLT hs] with _ h using h.1
        · intro C hC
          let scale (t : ℝ) := ((t - (s : ℝ)) ^ γ)⁻¹
          have hScale (t : ℝ) (hst : (s : ℝ) < t) :
              eLpNorm (scale t • (g t - g s)) r volume = q s t := by
            have hp := Real.rpow_pos_of_pos (sub_pos.mpr hst) γ
            simp only [eLpNorm_const_smul, scale, q, Real.enorm_eq_ofReal (inv_nonneg.mpr hp.le),
              ENNReal.ofReal_inv_of_pos hp, div_eq_mul_inv, mul_comm]
          have hScaleLim : Tendsto scale (𝓝[<] T) (𝓝 (scale T)) := by
            have hp := Real.rpow_pos_of_pos (sub_pos.mpr hs) γ
            have hPow :=
              (Real.continuousAt_rpow_const _ γ (Or.inl (sub_ne_zero.mpr hs.ne'))).tendsto
            exact ((hPow.comp (tendsto_id.sub_const (s : ℝ))).inv₀ hp.ne').mono_left
              nhdsWithin_le_nhds
          rw [← hScale T hs]
          refine Lp.eLpNorm_le_of_ae_tendsto (u := 𝓝[<] T) (f := fun t => scale t • (g t - g s))
            ?_ (fun t => ((hg t).sub (hg s)).const_smul (scale t))
            (((hg T).sub (hg s)).const_smul (scale T)) ?_
          · filter_upwards [hC, Ioo_mem_nhdsLT hs] with t ht hst
            rwa [hScale t hst.1]
          · filter_upwards [hpoint] with x hx
            exact hScaleLim.smul (hx.sub_const (g s x))
      · have hzero {u : ℝ} (hu : u ≤ T) : (⨆ t ∈ Ioc (s : ℝ) u, q s t) = 0 := by
          refine le_antisymm (iSup₂_le fun t ht => ?_) zero_le
          exact (not_lt_of_ge (ht.2.trans hu)) (hs ▸ ht.1) |>.elim
        rw [hzero le_rfl]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : u < T)
        exact (hzero hu.le).symm
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
      exact iSup_mono fun _ => iSup₂_le fun t ht =>
        le_iSup₂_of_le t (Ioc_subset_Ioc_right hs.le ht) le_rfl
  have hEq (u : ℝ) (hu : u ≤ T) :
      (⨆ s ∈ Icc 0 u, ⨆ t ∈ Ioc s u, q s t) = F u := by
    apply le_antisymm
    · refine iSup₂_le fun s hs => le_iSup_of_le ⟨s, Icc_subset_Icc_right hu hs⟩ le_rfl
    · refine iSup_le fun s => iSup₂_le fun t ht => ?_
      exact le_iSup₂_of_le (s : ℝ) ⟨s.property.1, ht.1.le.trans ht.2⟩
        (le_iSup₂_of_le t ht le_rfl)
  have hSemi : Tendsto (fun u => ⨆ s ∈ Icc 0 u, ⨆ t ∈ Ioc s u, q s t) (𝓝[<] T)
      (𝓝 (⨆ s ∈ Icc 0 T, ⨆ t ∈ Ioc s T, q s t)) := by
    rw [hEq T le_rfl]
    refine hF.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
    exact (hEq s hs.le).symm
  exact hsup.add hSemi

/-- Internal (#100; endpoint). The guarded negative temporal norm exhausts the slab. -/
private theorem timeReg_tendsto_left {T a : ℝ} (hT : 0 < T) (ha : a < 0) (r : ℝ≥0∞)
    (f : ℝ → Torus2 → E) (hfinite : timeRegLrENorm T a r f < ⊤) :
    Tendsto (fun s => timeRegLrENorm s a r f) (𝓝[<] T) (𝓝 (timeRegLrENorm T a r f)) := by
  classical
  have h : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioc 0 T)).prod volume) ∧
      ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun s => f s x) (Ioc 0 T) := by
    by_contra hn
    simp [timeRegLrENorm, ha, hn] at hfinite
  let P (t : ℝ) (x : Torus2) := ∫ s in Ioc 0 (min (max 0 t) T), f s x
  have hP (t : ℝ) (ht : t ∈ Icc 0 T) (x : Torus2) : P t x = ∫ s in (0 : ℝ)..t, f s x := by
    rw [intervalIntegral.integral_of_le ht.1]
    simp only [P, max_eq_right ht.1, min_eq_left ht.2]
  have hm (t : ℝ) : AEStronglyMeasurable (P t) volume := by
    have hsub : Ioc 0 (min (max 0 t) T) ⊆ Ioc 0 T := Ioc_subset_Ioc_right (min_le_right _ _)
    exact AEStronglyMeasurable.integral_prod_right'
      (h.1.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ hsub) le_rfl)).prod_swap
  have hc : ∀ᵐ x ∂(volume : Measure Torus2), ContinuousOn (fun t => P t x) (Icc 0 T) := by
    filter_upwards [h.2] with x hx
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hx
    have h0 : (0 : ℝ) ∈ uIcc 0 T := left_mem_uIcc
    have hcont := intervalIntegral.continuousOn_primitive_interval' hi h0
    rw [uIcc_of_le hT.le] at hcont
    exact hcont.congr fun t ht => hP t ht x
  have hEq (s : ℝ) (hs : s ≤ T) :
      timeRegLrENorm s a r f = timeHolderLrENorm s (1 + a) r P := by
    have hsub : Ioc 0 s ⊆ Ioc 0 T := Ioc_subset_Ioc_right hs
    have h' : AEStronglyMeasurable (Function.uncurry f)
        ((volume.restrict (Ioc 0 s)).prod volume) ∧
        ∀ᵐ x ∂(volume : Measure Torus2), IntegrableOn (fun t => f t x) (Ioc 0 s) :=
      ⟨h.1.mono_measure (Measure.prod_mono (Measure.restrict_mono_set _ hsub) le_rfl),
        h.2.mono fun _ hx => hx.mono_set hsub⟩
    rw [timeRegLrENorm, ite_eq_left ha, ite_eq_left h']
    have hP' (t : ℝ) (ht : t ∈ Icc 0 s) : (fun x => ∫ u in (0 : ℝ)..t, f u x) = P t :=
      funext fun x => (hP t (Icc_subset_Icc_right hs ht) x).symm
    unfold timeHolderLrENorm
    congr 1
    · exact iSup_congr fun t => iSup_congr fun ht =>
        congrArg (fun g => eLpNorm g r volume) (hP' t ht)
    · refine iSup_congr fun v => iSup_congr fun hv => iSup_congr fun t => iSup_congr fun ht => ?_
      exact congrArg₂ (fun gt gv => eLpNorm (gt - gv) r volume / ENNReal.ofReal ((t - v) ^ (1 + a)))
        (hP' t ⟨hv.1.trans ht.1.le, ht.2⟩) (hP' v hv)
  rw [hEq T le_rfl]
  refine (timeHolder_tendsto_left hT (1 + a) r P hm hc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
  exact (hEq s hs.le).symm

end TemporalEndpoint

section BlockEndpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; endpoint). A weighted parabolic word exhausts the positive slab. -/
private theorem weightedWordSup_tendsto_left {B : ℝ → Torus2 → OneFormVal 𝔤}
    {T : ℝ} (hT : 0 < T) (η : ℝ) {φ : ℝ → Torus2 → E}
    (hc : IsParabolicC10On act B T φ) {w : List (Option (Fin 2))}
    (hw : parabolicOrder w ≤ 10) :
    Tendsto (fun s => weightedWordSup act B s η φ w) (𝓝[<] T)
      (𝓝 (weightedWordSup act B T η φ w)) := by
  let g (x : Torus2) (t : ℝ) :=
    ENNReal.ofReal (t ^ (-η / 2)) * ‖spaceTimeDerivativeWord act B T φ w t x‖ₑ
  let F (s : ℝ) := ⨆ x : Torus2, ⨆ t ∈ Ioc (0 : ℝ) s, g x t
  have hF : Tendsto F (𝓝[<] T) (𝓝 (F T)) := by
    refine tendsto_iSup_of_eventually_le (fun x => ?_) ?_
    · apply runningSup_tendsto_left (P := fun t => 0 < t)
      · filter_upwards [Ioo_mem_nhdsLT hT] with _ ht using ht.1
      · intro C hC
        have hword : Tendsto (fun t => spaceTimeDerivativeWord act B T φ w t x) (𝓝[<] T)
            (𝓝 (spaceTimeDerivativeWord act B T φ w T x)) := by
          have htime := (hc w hw).1.comp (continuous_id.prodMk continuous_const).continuousOn
            (fun t ht => (show (t, x) ∈ Ioc (0 : ℝ) T ×ˢ univ from ⟨ht, mem_univ _⟩))
          refine (htime T ⟨hT, le_rfl⟩).mono_left (nhdsWithin_le_of_mem ?_)
          filter_upwards [Ioo_mem_nhdsLT hT] with _ ht using ⟨ht.1, ht.2.le⟩
        have hp : Tendsto (fun t : ℝ => ENNReal.ofReal (t ^ (-η / 2))) (𝓝[<] T)
            (𝓝 (ENNReal.ofReal (T ^ (-η / 2)))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp
            ((Real.continuousAt_rpow_const _ _ (Or.inl hT.ne')).tendsto.mono_left
              nhdsWithin_le_nhds)
        exact le_of_tendsto (ENNReal.Tendsto.mul hp
          (Or.inl (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hT _)).ne')
          ((continuous_enorm.tendsto _).comp hword)
          (Or.inr ENNReal.ofReal_ne_top)) hC
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
      exact iSup_mono fun _ => iSup₂_le fun t ht =>
        le_iSup₂_of_le t (Ioc_subset_Ioc_right hs.le ht) le_rfl
  have hEq (s : ℝ) (hs : s ≤ T) : weightedWordSup act B s η φ w = F s := by
    unfold weightedWordSup F
    apply le_antisymm
    · refine iSup₂_le fun t ht => iSup_le fun x => ?_
      rw [spaceTimeDerivativeWord_restrict hs hc hw t ht]
      exact le_iSup_of_le x (le_iSup₂_of_le t ht le_rfl)
    · refine iSup_le fun x => iSup₂_le fun t ht => ?_
      exact le_iSup₂_of_le t ht (le_iSup_of_le x (by
        rw [spaceTimeDerivativeWord_restrict hs hc hw t ht]))
  rw [hEq T le_rfl]
  refine hF.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
  exact (hEq s hs.le).symm

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; endpoint). The parabolic block norm exhausts the positive slab. -/
private theorem solBlock_tendsto_left {B : ℝ → Torus2 → OneFormVal 𝔤}
    {T : ℝ} (hT : 0 < T) (α η M : ℝ) (φ : ℝ → Torus2 → E)
    (hfinite : solBlockNorm act B T α η M φ < ⊤) :
    Tendsto (fun s => solBlockNorm act B s α η M φ) (𝓝[<] T)
      (𝓝 (solBlockNorm act B T α η M φ)) := by
  have hc := isParabolicC10On_of_solBlockNorm_ne_top hfinite.ne
  let F (m : Fin 11) (s : ℝ) := ENNReal.ofReal (M ^ (α - (m : ℕ))) *
    weightedSpaceTimeSup act B s η φ m
  have hEq (s : ℝ) (hs : s ≤ T) : solBlockNorm act B s α η M φ = ⨆ m, F m s := by
    rw [solBlockNorm, ite_eq_left (hc.restrict hs)]
  have hF : Tendsto (fun s => ⨆ m, F m s) (𝓝[<] T) (𝓝 (⨆ m, F m T)) := by
    refine tendsto_iSup_of_eventually_le (fun m => ?_) ?_
    · apply ENNReal.Tendsto.const_mul _ (Or.inr ENNReal.ofReal_ne_top)
      unfold weightedSpaceTimeSup
      apply tendsto_list_sum
      intro w hw
      have hOrder := ((mem_spaceTimeWords_iff _ _).mp hw).le.trans (Nat.le_of_lt_succ m.isLt)
      exact weightedWordSup_tendsto_left hT η hc hOrder
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
      simpa only [← hEq s hs.le, ← hEq T le_rfl] using solBlockNorm_restrict_le hs.le α η M φ
  rw [hEq T le_rfl]
  exact hF.congr' (by
    filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
    exact (hEq s hs.le).symm)

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; endpoint). Modified blocks exhaust both the solution and temporal terms. -/
private theorem modSolBlock_tendsto_left {B : ℝ → Torus2 → OneFormVal 𝔤}
    {T ϰ α M : ℝ} (hT : 0 < T) (hα : α < 0) (hM : 0 < M) (φ : ℝ → Torus2 → E)
    (hfinite : modSolBlockNorm act B ϰ T α M φ < ⊤) :
    Tendsto (fun s => modSolBlockNorm act B ϰ s α M φ) (𝓝[<] T)
      (𝓝 (modSolBlockNorm act B ϰ T α M φ)) := by
  let F (a : ℝ) (m : Fin 11) (s : ℝ) := ENNReal.ofReal (M ^ (-a + α - (m : ℕ))) *
    ((spaceTimeWords m).map fun w =>
      timeRegLrENorm s (a / 2) (ENNReal.ofReal (rOf ϰ))
        (spaceTimeDerivativeWord act B s φ w)).sum
  have hEq (s : ℝ) : modSolBlockNorm act B ϰ s α M φ =
      solBlockNorm act B s α 0 M φ + ⨆ a : Icc (-1 : ℝ) α, ⨆ m, F a m s := by
    rw [modSolBlockNorm, iSup_subtype]
  rw [hEq T] at hfinite
  have hSol : solBlockNorm act B T α 0 M φ < ⊤ := (le_self_add).trans_lt hfinite
  have hc := isParabolicC10On_of_solBlockNorm_ne_top hSol.ne
  have hBound (a : Icc (-1 : ℝ) α) (m : Fin 11) : F a m T < ⊤ :=
    (le_iSup_of_le a (le_iSup (F a · T) m)).trans_lt (le_add_self.trans_lt hfinite)
  have hWordOrder {m : Fin 11} {w : List (Option (Fin 2))} (hw : w ∈ spaceTimeWords m) :
      parabolicOrder w ≤ 10 :=
    ((mem_spaceTimeWords_iff _ _).mp hw).le.trans (Nat.le_of_lt_succ m.isLt)
  have hLe {s : ℝ} (hs : s ≤ T) (a : Icc (-1 : ℝ) α) (m : Fin 11) : F a m s ≤ F a m T := by
    dsimp only [F]
    refine mul_le_mul_right (List.sum_le_sum fun w hw => ?_) _
    have ha : (a : ℝ) / 2 < 0 := by linarith [a.property.2]
    rw [timeRegLrENorm_congr_of_neg _ ha (spaceTimeDerivativeWord_restrict hs hc (hWordOrder hw))]
    exact timeReg_restrict ha hs _ _
  have hF : Tendsto (fun s => ⨆ a : Icc (-1 : ℝ) α, ⨆ m, F a m s) (𝓝[<] T)
      (𝓝 (⨆ a : Icc (-1 : ℝ) α, ⨆ m, F a m T)) := by
    refine tendsto_iSup_of_eventually_le (fun a => ?_) ?_
    · refine tendsto_iSup_of_eventually_le (fun m => ?_) ?_
      · apply ENNReal.Tendsto.const_mul _ (Or.inr ENNReal.ofReal_ne_top)
        apply tendsto_list_sum
        intro w hw
        have ha : (a : ℝ) / 2 < 0 := by linarith [a.property.2]
        have hwordLt : timeRegLrENorm T ((a : ℝ) / 2) (ENNReal.ofReal (rOf ϰ))
            (spaceTimeDerivativeWord act B T φ w) < ⊤ := by
          apply lt_top_iff_ne_top.mpr
          intro htop
          have hsum := List.single_le_sum (fun (_ : ℝ≥0∞) _ => zero_le) _
            (List.mem_map.mpr ⟨w, hw, rfl⟩ :
              timeRegLrENorm T ((a : ℝ) / 2) (ENNReal.ofReal (rOf ϰ))
                (spaceTimeDerivativeWord act B T φ w) ∈
                  (spaceTimeWords m).map (fun v => timeRegLrENorm T ((a : ℝ) / 2)
                    (ENNReal.ofReal (rOf ϰ)) (spaceTimeDerivativeWord act B T φ v)))
          rw [htop] at hsum
          have hpos := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hM (-a + α - (m : ℕ)))
          exact (hBound a m).ne (by simp [F, top_le_iff.mp hsum, ENNReal.mul_top hpos.ne'])
        refine (timeReg_tendsto_left hT ha _ _ hwordLt).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
        exact (timeRegLrENorm_congr_of_neg _ ha
          (spaceTimeDerivativeWord_restrict hs.le hc (hWordOrder hw))).symm
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
        exact iSup_mono fun m => hLe hs.le a m
    · filter_upwards [self_mem_nhdsWithin] with s (hs : s < T)
      exact iSup_mono fun a => iSup_mono fun m => hLe hs.le a m
  rw [hEq T]
  exact ((solBlock_tendsto_left hT α 0 M φ hSol).add hF).congr fun s => (hEq s).symm

end BlockEndpoint

/-- Internal (#100; endpoint). Exhaust a dyadic supremum with a stable index set. -/
private theorem dyadicSup_tendsto_left {T : ℝ} (hT : 0 < T) (hCap : T ≤ 1 / 128)
    (F : ℕ → ℝ → ℝ≥0∞)
    (hF : ∀ j, lowDyadicScale T ≤ (2 : ℝ) ^ j → Tendsto (F j) (𝓝[<] T) (𝓝 (F j T)))
    (hMono : ∀ j s, 0 < s → s ≤ T → F j s ≤ F j T) :
    Tendsto (fun s => ⨆ j, ⨆ (_ : lowDyadicScale s ≤ (2 : ℝ) ^ j), F j s) (𝓝[<] T)
      (𝓝 (⨆ j, ⨆ (_ : lowDyadicScale T ≤ (2 : ℝ) ^ j), F j T)) := by
  let I := {j : ℕ | lowDyadicScale T ≤ (2 : ℝ) ^ j}
  have hlim : Tendsto (fun s => ⨆ j : I, F j s) (𝓝[<] T) (𝓝 (⨆ j : I, F j T)) := by
    refine tendsto_iSup_of_eventually_le (fun j => hF j j.property) ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact iSup_mono fun j => hMono j s hs.1 hs.2.le
  rw [iSup_subtype] at hlim
  refine hlim.congr' ?_
  filter_upwards [lowDyadicScale_eventuallyEq_left hT hCap] with s hs
  rw [iSup_subtype, show lowDyadicScale s = lowDyadicScale T from hs]
  rfl

section SequenceEndpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E}

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; endpoint). Exhaust the quadratic sequence solution norm. -/
private theorem solNorm_tendsto_left {B : ℝ → Torus2 → OneFormVal 𝔤} {T α η : ℝ}
    (hT : 0 < T) (hCap : T ≤ 1 / 128) (φ : ℕ → ℝ → Torus2 → E)
    (hfinite : solNorm act B T α η φ < ⊤) :
    Tendsto (fun s => solNorm act B s α η φ) (𝓝[<] T) (𝓝 (solNorm act B T α η φ)) :=
  dyadicSup_tendsto_left hT hCap _ (fun j hj =>
    solBlock_tendsto_left hT α η _ (φ j)
      (((solNorm_le_iff α η φ).mp le_rfl j hj).trans_lt hfinite))
    (fun j _ _ hs => solBlockNorm_restrict_le hs α η _ (φ j))

omit [FiniteDimensional ℝ 𝔤] in
/-- Internal (#100; endpoint). Exhaust the modified linear sequence solution norm. -/
private theorem modSolNorm_tendsto_left {B : ℝ → Torus2 → OneFormVal 𝔤} {ϰ T α : ℝ}
    (hT : 0 < T) (hCap : T ≤ 1 / 128) (hα : α < 0)
    (φ : ℕ → ℝ → Torus2 → E) (hfinite : modSolNorm act B ϰ T α φ < ⊤) :
    Tendsto (fun s => modSolNorm act B ϰ s α φ) (𝓝[<] T) (𝓝 (modSolNorm act B ϰ T α φ)) :=
  dyadicSup_tendsto_left hT hCap _ (fun j hj =>
    modSolBlock_tendsto_left hT hα (pow_pos (by norm_num : (0 : ℝ) < 2) j) (φ j)
      (((modSolNorm_le_iff ϰ α φ).mp le_rfl j hj).trans_lt hfinite))
    (fun j _ _ hs => modSolBlockNorm_restrict_le hα hs _ (φ j))

end SequenceEndpoint

/-- Internal (#100; endpoint). Each size term exhausts the slab with fixed enhancement fields. -/
private theorem enhancedSize_tendsto_left (S : YMHSetting n 𝔤 V) (B : ℝ → Torus2 → Conn)
    {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ) (hθ : 0 < thetaOf ϰ)
    (hT : 0 < T) (hCap : T ≤ 1 / 128) (D : EnhancedData 𝔤 V)
    (hfinite : enhancedDataSize S B ϰ T D < ⊤) :
    Tendsto (fun s => enhancedDataSize S B ϰ s D) (𝓝[<] T) (𝓝 (enhancedDataSize S B ϰ T D)) := by
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hthird : 0 < (1 / 3 : ℝ) := by norm_num
  simp only [enhancedDataSize, ENNReal.add_lt_top, ENNReal.rpow_lt_top_iff_of_pos hhalf,
    ENNReal.rpow_lt_top_iff_of_pos hthird, ENNReal.sum_lt_top] at hfinite
  rcases hfinite with ⟨⟨⟨⟨⟨⟨⟨hLin, hQConn⟩, hQHiggs⟩, hQMixed⟩,
    ⟨⟨⟨⟨⟨hDConn, hDHiggs⟩, hDMixed⟩, hDHiggsConn⟩, hDHiggsHiggs⟩, hDDiv⟩⟩,
    hPara⟩, hTwo⟩, hThree⟩
  have hκ' : -kappaOf ϰ < 0 := neg_lt_zero.mpr hκ
  have hθ' : -thetaOf ϰ < 0 := neg_lt_zero.mpr hθ
  have hκ'' : -3 * kappaOf ϰ / 2 < 0 := by linarith
  have hderiv :=
    (((((timeReg_tendsto_left hT hθ' _ _ hDConn).add
      (timeReg_tendsto_left hT hθ' _ _ hDHiggs)).add
      (timeReg_tendsto_left hT hθ' _ _ hDMixed)).add
      (timeReg_tendsto_left hT hθ' _ _ hDHiggsConn)).add
      (timeReg_tendsto_left hT hθ' _ _ hDHiggsHiggs)).add
      (timeReg_tendsto_left hT hθ' _ _ hDDiv)
  have hpara := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun i hi =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun l hl =>
      timeReg_tendsto_left hT hθ' _ _ (hPara i hi l hl)
  have h₁ := (modSolNorm_tendsto_left hT hCap hκ' _ hLin).add
    ((solNorm_tendsto_left hT hCap _ hQConn).ennrpow_const (1 / 2))
  have h₂ := h₁.add ((solNorm_tendsto_left hT hCap _ hQHiggs).ennrpow_const (1 / 2))
  have h₃ := h₂.add ((solNorm_tendsto_left hT hCap _ hQMixed).ennrpow_const (1 / 2))
  have h₄ := h₃.add (hderiv.ennrpow_const (1 / 3))
  have h₅ := h₄.add (hpara.ennrpow_const (1 / 2))
  have h₆ := h₅.add ((timeReg_tendsto_left hT hκ' _ _ hTwo).ennrpow_const (1 / 2))
  exact h₆.add ((timeReg_tendsto_left hT hκ'' _ _ hThree).ennrpow_const (1 / 3))

/-- Internal (#100; horizon restriction).
With a finite size on the closed cap, the size on any positive subhorizon
is recovered by increasing shorter horizons up to it. -/
@[expose] def sizeAt_tendsto_left_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {ϰ cap T : ℝ} {χ ρ : ℝ → ℝ} (d : Prepared S) (w : ℝ → TestDual Noise),
    0 < kappaOf ϰ → 0 < thetaOf ϰ → 0 < T → T ≤ cap → cap ≤ 1 / 128 →
    χ ∈ dyadicCutoffClass → sizeAt S ϰ cap χ ρ d w < ⊤ →
    Tendsto (fun s => sizeAt S ϰ s χ ρ d w) (𝓝[<] T) (𝓝 (sizeAt S ϰ T χ ρ d w))

/-- Internal (#100; endpoint). The full cutoff supremum exhausts the closed endpoint. -/
theorem sizeAt_tendsto_left_internal_thm (S : YMHSetting n 𝔤 V) :
    sizeAt_tendsto_left_internal S := by
  intro ϰ cap T χ ρ d w hκ hθ hT hTcap hCap hχ hfinite
  have hCapT := hTcap.trans hCap
  have hData : enhancedData_size_distance_restrict_internal S :=
    enhancedData_size_distance_restrict_internal_thm S
  have hfiniteT : sizeAt S ϰ T χ ρ d w < ⊤ :=
    (iSup_mono (hData d w hκ hθ hT hTcap hCap hχ).1).trans_lt hfinite
  unfold sizeAt
  refine tendsto_iSup_of_eventually_le (fun m => ?_) ?_
  · have hmT : enhancedDataSize S d.B ϰ T (dataAt S ϰ T χ ρ d w m) < ⊤ := by
      apply lt_of_le_of_lt _ hfiniteT
      exact le_iSup (fun j => enhancedDataSize S d.B ϰ T (dataAt S ϰ T χ ρ d w j)) m
    refine (enhancedSize_tendsto_left S d.B hκ hθ hT hCapT _ hmT).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact (enhancedSize_congr S d.B hκ hθ (dataAt_eqOn S d w m hs.1 hs.2.le hCapT hχ)).symm
  · filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact iSup_mono (hData d w hκ hθ hs.1 hs.2.le hCapT hχ).1

/-- Internal (#100; horizon restriction).
Endpoint attainment from cap regularity and left exhaustion of the
actual fixed-reference running norms of the same linear limit. -/
@[expose] def ordinaryLifetime_attained_of_cap_internal (S : YMHSetting n 𝔤 V) : Prop :=
  ∀ {ϰ : ℝ} {cap : ℝ≥0} {χ ρ : ℝ → ℝ} (d : Prepared S)
    (Bext : ℝ → Torus2 → Conn) (w : ℝ → TestDual Noise)
    (U : ℝ → TestDual Conn) (Z : ℝ → TestDual V),
    0 < kappaOf ϰ → kappaOf ϰ < 1 / 2 → 0 < thetaOf ϰ →
    (cap : ℝ) ≤ 1 / 128 → χ ∈ dyadicCutoffClass →
    sizeAt S ϰ cap χ ρ d w < ⊤ →
    Tendsto (distanceAt S ϰ cap χ ρ d w) atTop (𝓝 0) →
    IsLinearLimit ϰ cap χ ρ d.q d.p w U Z →
    (∀ T : ℝ, 0 < T → T ≤ cap →
      Tendsto (fun s => max (linearConnTest S ϰ cap s Bext U)
          (linearHiggsTest S ϰ cap s Bext Z)) (𝓝[<] T)
        (𝓝 (max (linearConnTest S ϰ cap T Bext U) (linearHiggsTest S ϰ cap T Bext Z)))) →
    let τ := ordinaryLifetime S ϰ cap χ ρ d Bext w
    0 < τ → certifiedAt S ϰ cap τ χ ρ d Bext w

/-- Internal (#100; endpoint). Each pathwise cutoff family has a unique tested limit. -/
private theorem isLinearLimit_eqOn {ϰ T : ℝ} (hκ : 0 < kappaOf ϰ)
    (hκ₂ : kappaOf ϰ ≤ 2) {χ ρ : ℝ → ℝ} {q : Kernel Conn} {p : Kernel V}
    {w : ℝ → TestDual Noise} {U U' : ℝ → TestDual Conn} {Z Z' : ℝ → TestDual V}
    (h : IsLinearLimit ϰ T χ ρ q p w U Z) (h' : IsLinearLimit ϰ T χ ρ q p w U' Z') :
    EqOn U U' (Ioc 0 T) ∧ EqOn Z Z' (Ioc 0 T) := by
  rcases h with ⟨_, _, _, _, A, H, hRep, hA, hH⟩
  rcases h' with ⟨_, _, _, _, A', H', hRep', hA', hH'⟩
  have hEq (m : ℕ) (t : ℝ) (ht : t ∈ Ioc 0 T) :
      A m t = A' m t ∧ H m t = H' m t :=
    ⟨(hRep m).2.2.2.2 t ht |>.1.testDual_eq ((hRep' m).2.2.2.2 t ht).1,
      (hRep m).2.2.2.2 t ht |>.2.testDual_eq ((hRep' m).2.2.2.2 t ht).2⟩
  constructor
  · intro t ht
    apply LinearMap.ext
    intro φ
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    exact tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hA φ)
      ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hA' φ).congr
        fun m => congrArg (fun v => v φ) (hEq m t ht).1.symm)
  · intro t ht
    apply LinearMap.ext
    intro φ
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
    exact tendsto_nhds_unique (tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hH φ)
      ((tendsto_apply_of_negHolderUniformLimit hκ hκ₂ ht' hH' φ).congr
        fun m => congrArg (fun v => v φ) (hEq m t ht).2.symm)

/-- Internal (#100; endpoint). Cap convergence and exhaustion certify the positive lifetime. -/
theorem ordinaryLifetime_attained_of_cap_internal_thm (S : YMHSetting n 𝔤 V) :
    ordinaryLifetime_attained_of_cap_internal S := by
  intro ϰ cap χ ρ d Bext w U Z hκ hκ₂ hθ hCap hχ hFinite hCauchy hLimit hTestLim
  dsimp only
  intro hτ
  let τ := ordinaryLifetime S ϰ cap χ ρ d Bext w
  have hτcap : τ ≤ cap := certifiedLifetime_le_cap
  have hτ0 : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hτcap' : (τ : ℝ) ≤ cap := NNReal.coe_le_coe.mpr hτcap
  have hData : enhancedData_size_distance_restrict_internal S :=
    enhancedData_size_distance_restrict_internal_thm S
  have hLτ := isLinearLimit_restrict_internal S hτ0 hτcap' hCap hχ d.q d.p hLimit
  have hκle : kappaOf ϰ ≤ 2 := by linarith
  have hBelow (s : ℝ) (hs : s ∈ Ioo 0 (τ : ℝ)) :
      certifiedAt S ϰ cap s.toNNReal χ ρ d Bext w := by
    have hs0 := Real.toNNReal_pos.mpr hs.1
    have hsc : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ hs.1.le
    have hlt : s.toNNReal < sSup {T : ℝ≥0 |
        0 < T ∧ T ≤ cap ∧ certifiedAt S ϰ cap T χ ρ d Bext w} :=
      NNReal.coe_lt_coe.mp (hsc.symm ▸ hs.2)
    obtain ⟨T, ⟨_, hTcap, hT⟩, hsT⟩ := exists_lt_of_lt_csSup' hlt
    exact certifiedAt_downward_of_data_restrict_internal S hData d Bext w
      hκ hθ hs0 hsT.le hTcap hCap hχ hT
  have hPow : Tendsto (fun s : ℝ => s ^ (-lambda1Of ϰ)) (𝓝[<] (τ : ℝ))
      (𝓝 ((τ : ℝ) ^ (-lambda1Of ϰ))) :=
    (Real.continuousAt_rpow_const _ _ (Or.inl hτ0.ne')).tendsto.mono_left nhdsWithin_le_nhds
  have hSize : sizeAt S ϰ τ χ ρ d w ≤ ENNReal.ofReal ((τ : ℝ) ^ (-lambda1Of ϰ)) := by
    refine le_of_tendsto_of_tendsto
      (sizeAt_tendsto_left_internal_thm S d w hκ hθ hτ0 hτcap' hCap hχ hFinite)
      ((ENNReal.continuous_ofReal.tendsto _).comp hPow) ?_
    filter_upwards [Ioo_mem_nhdsLT hτ0] with s hs
    have h := (hBelow s hs).1.1
    rwa [Real.coe_toNNReal _ hs.1.le] at h
  have hDist : Tendsto (distanceAt S ϰ τ χ ρ d w) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hCauchy
      (fun _ => zero_le) (hData d w hκ hθ hτ0 hτcap' hCap hχ).2
  refine ⟨⟨hSize, hDist, U, Z, hLτ⟩, U, Z, hLτ, ?_⟩
  refine le_of_tendsto_of_tendsto (hTestLim _ hτ0 hτcap')
    ((ENNReal.continuous_ofReal.tendsto _).comp (hPow.div_const 2)) ?_
  filter_upwards [Ioo_mem_nhdsLT hτ0] with s hs
  have hsCap : s ≤ (cap : ℝ) := hs.2.le.trans hτcap'
  obtain ⟨_, U', Z', hL, hTest⟩ := hBelow s hs
  rw [Real.coe_toNNReal _ hs.1.le] at hL hTest
  have hLs := isLinearLimit_restrict_internal S hs.1 hsCap hCap hχ d.q d.p hLimit
  obtain ⟨hU, hZ⟩ := isLinearLimit_eqOn hκ hκle hL hLs
  have hConn : linearConnTest S ϰ cap s Bext U' = linearConnTest S ϰ cap s Bext U :=
    iSup_congr fun t => iSup_congr fun ht => by rw [hU ht]
  have hHiggs : linearHiggsTest S ϰ cap s Bext Z' = linearHiggsTest S ϰ cap s Bext Z :=
    iSup_congr fun t => iSup_congr fun ht => by rw [hZ ht]
  rwa [hConn, hHiggs] at hTest

/-- Internal (#100; horizon restriction).
The full size supremum over any terminal window equals its value at the right
endpoint, by the enhanced-data comparison. -/
theorem windowSup_sizeAt_eq_of_data_restrict_internal (S : YMHSetting n 𝔤 V)
    (hData : enhancedData_size_distance_restrict_internal S)
    {ϰ T : ℝ} {χ ρ : ℝ → ℝ} (d : Prepared S) (w : ℝ → TestDual Noise)
    (hκ : 0 < kappaOf ϰ) (hθ : 0 < thetaOf ϰ)
    (hT0 : 0 < T) (hT : T ≤ 1 / 128) (hχ : χ ∈ dyadicCutoffClass) :
    (⨆ s ∈ Icc (T / 2) T, sizeAt S ϰ s χ ρ d w) = sizeAt S ϰ T χ ρ d w := by
  apply le_antisymm
  · refine iSup₂_le fun s hs => iSup_mono ?_
    exact (hData d w hκ hθ ((half_pos hT0).trans_le hs.1) hs.2 hT hχ).1
  · exact le_iSup₂_of_le T (show T ∈ Icc (T / 2) T from ⟨half_le_self hT0.le, le_rfl⟩) le_rfl

/-- Internal (#100; horizon restriction).
Once sections are adapted, the original certificate supremum is a stopping time. -/
theorem ordinaryLifetime_isStoppingTime_of_data_restrict_internal
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 mΩ} [𝓕.IsRightContinuous]
    (S : YMHSetting n 𝔤 V)
    {ϰ : ℝ} {cap : ℝ≥0} {χ ρ : ℝ → ℝ} (d : Prepared S)
    (Bext : ℝ → Torus2 → Conn) (W : Ω → ℝ → TestDual Noise)
    (hκ : 0 < kappaOf ϰ) (hθ : 0 < thetaOf ϰ) (hcap : (cap : ℝ) ≤ 1 / 128)
    (hχ : χ ∈ dyadicCutoffClass)
    (hadapted : ∀ T : ℝ≥0, 0 < T → T ≤ cap →
      MeasurableSet[𝓕 T] {ω | certifiedAt S ϰ cap T χ ρ d Bext (W ω)}) :
    IsStoppingTime 𝓕 (fun ω => (ordinaryLifetime S ϰ cap χ ρ d Bext (W ω) : WithTop ℝ≥0)) := by
  exact isStoppingTime_certifiedLifetime hadapted fun ω t u ht htu hu h =>
    certifiedAt_downward_of_data_restrict_internal S
      (enhancedData_size_distance_restrict_internal_thm S) d Bext (W ω)
      hκ hθ ht htu hu hcap hχ h

end YangMillsGlobal

end
