# YM flow from rough data, covariant Hölder norms, initial class ℐ_T: source notes (Stream A, issue #27)

Status: research notes, 2026-11-16, session 7. Evidence only: nothing here is approved or
frozen. Source reading and Lean sketches by an Opus research agent briefed by the orchestrator
(edited nothing; probe deleted); the orchestrator spot-checked L1650–1676, L1692, L2540–2545,
L6255–6262, L13363–13373 against the pinned source (sha256 `ab21a814…e96b7c`). Design items
refer to `formalization/PHASE2-DESIGN.md`: 5 (YM flow from rough data), 7 (covariant Hölder
norms), 8 (initial class ℐ_T).

## Key findings

1. **Item 5 adds no new analysis.** It is the frozen `hBcont` pattern of the propagator
   theorems (a curve of distributions, 𝒞^{−κ}-continuous on [0, T], representing B(t) for
   t > 0) plus "value A₀ at time 0", on top of `IsYMFlowOn S (Ioc 0 T) B`.
2. **The derivative norm is a sum over directions** (`notation:higher-derivatives`,
   L2540–2545): ‖∇^{(1)}_{B(s)} v‖_{L^∞} = Σ_i ‖∇_{B(s),i} v‖_{L^∞}, not the sup of the pointwise
   norm of the pair.
3. **Only k = 1 and α = −κ occur in the closure.** The k ≥ 1 version (L6257–6261) is used only
   in proof-side propositions (L1624, L6301).
4. **The global norms of `defn:covariant_Holder_global` (item 16) reuse item 7** with
   T := (T^{(1)} ∧ T^{(2)})(A⁺) and background the smooth YM flow Ψ_s(A⁺) from A⁺ (L13361 says
   it is "a special case of" `defn:covariant_Holder`).
5. **`IsPropagationFrom` must not be reused for B.** `IsYMFlowOn S I B` is definitionally
   `IsClassicalSolOn (fun _ φ x => -covDivCurvature S φ x) I B` (checked, `Iff.rfl`), but
   `IsPropagationFrom` adds sup t^{κ/2}‖B(t)‖ < ∞, a consequence of the ℐ_T bounds (L6166), not
   part of ℐ_T (HARD RULE 2). Item 5 gets its own predicate.

## 1. Transcription

- **YM flow** (L1095–1099): ∂_t B = −∇_B^* F_B; frozen `IsYMFlowOn`.
- **"With initial data A₀"** for a rough flow: wherever spelled out it is convergence in 𝒞^{−κ}:
  L6230 ("B(t) → A in 𝒞^{−κ}_x as t ↓ 0"), L6301, L6326, L13395; L1929 ("B(0) = g•A₀" with
  B ∈ C⁰_t𝒞^{−κ}([0, 1])). `main:prop-YMHF-rough-data` (L1618–1633) is a proposition, outside
  the closure.
- **ℐ_T** (`main:eq-initial-class`, L1650–1658): {(A₀, Φ₀) ∈ 𝒞^{−κ}_x(𝕋², 𝔤² × V) : ∃ YM
  gradient flow B ∈ C⁰_t𝒞^{−κ}_x([0, T] × 𝕋², 𝔤²) ∩ C^∞_{t,x}((0, T] × 𝕋², 𝔤²) with initial
  data A₀ satisfying ‖t^{(1+κ)/2} F_B‖_{L^∞_{t,x}}, ‖t^{(2+κ)/2} ∇_B^* F_B‖_{L^∞_{t,x}} < ∞,
  ‖Φ₀‖_{𝒞^{−κ}_{A₀,T}} < ∞}. The norm is that of `defn:covariant_Holder` (L1659). No range for T
  is stated.
- **Remark `remark:initial-class-time`** (L1662–1676): ℐ_T = ℐ_1 for T ∈ (0, 1] (the flow
  extends to [0, 1] by Rad92; global well-posedness of the linear covariant heat equation gives
  the norm statement). T is kept to emphasise [0, T] in `main:thm-covariant-local`.
- **`defn:covariant_Holder`** (L6247–6262): "Let A, B be as in Notation `linear-propagation`.
  Let α < 1, T > 0." For a W-valued one-form u₀ "such that e^{sΔ^F_A}u₀ is well-defined for all
  s ∈ (0, T]" (an implicit existence claim):
  ‖u₀‖_{𝒞^α_{A,F,T}} := max_{0≤m≤1} sup_{s∈(0,T]} (s^{(−α+m)/2} ∧ 1) ‖∇^{(m)}_{B(s)} e^{sΔ^F_A}u₀‖_{L^∞_x};
  likewise ‖v₀‖_{𝒞^α_{A,T}} with e^{sΔ_A}v₀ for a W-valued distribution v₀. The k-version
  (L6257–6261) takes the max over 0 ≤ m ≤ k. Gauge invariance (Remark L6264–6270) is a theorem.
- **Pointwise norms:** one-forms |C| = (Σ_i |C_i|²)^{1/2} (L2601; frozen `OneFormVal`); two-forms
  |Q| = (½ Σ_{ij} |Q_ij|²)^{1/2} (L2606; frozen `twoFormNorm`); ∇ of a one-form is not spelled
  out (componentwise on the flat torus, consistent with R-021 (8)).
- **R-021 (1) applied to the norm:** the subscript A₀ in 𝒞^{−κ}_{A₀,T} refers to "the unique flow
  from A₀" (L6230), whose uniqueness the paper leaves open (L6338); under R-021 the norm is
  relative to the ℐ_T witness B. (That witness is unique by `lemma:ymgf-low-regularity-uniqueness`,
  L6325–6331, since in d = 2 the ∇^*F and ∇F bounds are equivalent.)
- **`defn:covariant_Holder_global`** (L13363–13373): A⁺ smooth; sup_{0≤m≤1} sup over
  s ∈ (0, (T^{(1)} ∧ T^{(2)})(A⁺)], ∇^{(m)}_{Ψ_s(A⁺)}; Ψ_t(A) is the YM flow from A (L13271).

## 2. Uses in the definitional closure

| # | Use | Parameters | What it needs |
|---|---|---|---|
| U1 | `thm:global_soft` (ii), L1944 | (A(t_m+), Φ(t_m+)) ∈ ℐ_{t_{m+1}−t_m} | the predicate in (κ, T, A₀, Φ₀) |
| U2 | `thm:global_hard` (ii), L2233 | the same with t̃_m | the same |
| U3 | `main:def-invnorm`, L1928–1933 (soft (iii)) | g•(A₀, Φ₀) ∈ ℐ_T, then ℐ_1 by the Remark; flow on [0, 1]; Ψ = propagation with T = 1 | flow part and propagation, not the norm; also ‖∇_B F_B‖ (item 14) |
| U4 | noise approximations, L1692 ("B a YM gradient flow as in (main:eq-initial-class)") → SYMH-ε → item (i) | flow part only | factor out the flow part of ℐ_T |
| U5 | `thm:global_hard` (v), L2243–2247 | ‖A⁻‖_{𝒞^{−κ}_{A⁺,F}}, ‖Φ⁻‖_{𝒞^{−κ}_{A⁺}}; A⁺ smooth | an actual value in [0, ∞] inside E[·^p], ⊤ when no propagation exists |

α = −κ and k = 1 in every use.

## 3. Lean design sketches (elaborated against the frozen library)

```lean
def IsYMFlowFrom (S : YMHSetting n 𝔤 V) (κ T : ℝ) (A₀ : TestDual (OneFormVal 𝔤))
    (B : ℝ → Torus2 → OneFormVal 𝔤) : Prop :=
  IsYMFlowOn S (Set.Ioc 0 T) B ∧
    ∃ A : ℝ → TestDual (OneFormVal 𝔤), IsContNegHolderOn (-κ) (Set.Icc 0 T) A ∧ A 0 = A₀ ∧
      ∀ t ∈ Set.Ioc 0 T, IsRepresentedBy (A t) (B t)

def IsInitialClassFlow (S) (κ T) (A₀) (B) : Prop :=   -- the flow part of ℐ_T (U4)
  IsYMFlowFrom S κ T A₀ B ∧
    (∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x, t ^ ((1 + κ) / 2) * twoFormNorm (curvature S (B t) x) ≤ C) ∧
    ∃ C : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x, t ^ ((2 + κ) / 2) * ‖covDivCurvature S (B t) x‖ ≤ C

noncomputable def covDOneForm (act) (A) (i : Fin 2) (ψ : Torus2 → OneFormVal E) (x) : OneFormVal E :=
  WithLp.toLp 2 fun j => covD act A i (fun y => ψ y j) x     -- mirrors covLapOneForm

noncomputable def covHolderNormOf (D : ℝ → Fin 2 → (Torus2 → F) → Torus2 → F) (α T : ℝ)
    (v : ℝ → Torus2 → F) : ℝ≥0∞ :=
  max (⨆ s ∈ Set.Ioc (0 : ℝ) T, ENNReal.ofReal (min (s ^ (-α / 2)) 1) * ⨆ x, ‖v s x‖ₑ)
    (⨆ s ∈ Set.Ioc (0 : ℝ) T, ENNReal.ofReal (min (s ^ ((-α + 1) / 2)) 1) *
      ∑ i : Fin 2, ⨆ x, ‖D s i (v s) x‖ₑ)

noncomputable def covHolderNorm (act) (κ α T) (B) (v₀ : TestDual E) : ℝ≥0∞ :=
  ⨅ (v) (_ : IsCovHeatPropagation act κ T B v₀ v), covHolderNormOf (fun s i => covD act (B s) i) α T v
-- covHolderNormCurv: the same with IsCovHeatPropagationCurv and covDOneForm

def InitialClass (S) (κ T) (A₀ : TestDual (OneFormVal 𝔤)) (Φ₀ : TestDual V) : Prop :=
  A₀ ∈ negHolderSpace (-κ) ∧ Φ₀ ∈ negHolderSpace (-κ) ∧
    ∃ B, IsInitialClassFlow S κ T A₀ B ∧
      ∃ v, IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ T B Φ₀ v ∧
        covHolderNormOf (fun s i => covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) (B s) i) (-κ) T v < ⊤
```

Checked in the probe: the ∃-v form of ℐ_T is equivalent to `covHolderNorm … < ⊤`; the ℐ_T
witness flow yields exactly the hypotheses `hB`, `hBcont`, `hF`, `hDF` of the frozen propagator
∃! theorems; the norm depends only on v on (0, T] and is 0 for T ≤ 0; the `max` form equals a
literal ⨆ over m ∈ Fin 2.

Design choices: values in ℝ≥0∞ (as `negHolderNorm`; a real `sSup` gives junk 0 on unbounded
sets); "e^{sΔ}v₀ well defined" via ⨅ over propagations (⊤ when none exists, so U5 implicitly
asserts existence, as the source does; the ∀-form would be vacuous, ⨆ over v gives junk 0);
α kept as a parameter (literal, α < 1); no general k (it would need an iterated-`covD`
construction that nothing in the closure uses).

## 4. Pitfalls

`torusPartial`/`covD` junk is harmless where v(s), B(s) are smooth (s ∈ (0, T]); ℐ_T is
degenerate for T ≤ 0 (all flow and propagation conditions vacuous); the weight
`ENNReal.ofReal (min (s^…) 1)` is positive for s > 0, so 0·⊤ never arises; the propagation class
already bounds t^{κ/2}‖v(t)‖, so for α = −κ only the m = 1 term adds content; L^∞ as a pointwise
sup is fine for continuous slices; U3 uses B on [0, 1] and the full ∇_B F_B, a different object
from ℐ_T's ∇^*F.

## Answers (ruling R-022, Sky Cao, 2026-11-16)

Q1 literal sum; Q2 componentwise; Q3 any T > 0 (mainly T ∈ (0, 1]), and t_{m+1} > t_m is intended
in items (ii); Q4 two-form norm for F_B, one-form norm for ∇^*F; Q5 B(t) → A₀ in 𝒞^{−κ}; Q6
explicit conjuncts; Q7 relative to the witness flow, ⊤ when no propagation exists; Q8 deferred
to stream D; Q9 option 1: freeze a uniqueness theorem for the ℐ_T flow (L6325–6331), proof
deferred; Q10 Ψ_s(A⁺) is the smooth YM flow with initial data A⁺. Full text in `RULINGS.md`,
R-022.

## Questions for the authors (as asked)

1. **Norm of ∇^{(1)}.** The literal sum Σ_i ‖∇_{B,i} v‖_{L^∞} of `notation:higher-derivatives`
   (L2540–2545), or sup_x of the pointwise norm of (∇_1 v, ∇_2 v)? Equivalent; the closure uses the
   norm only through "< ∞" and "≤ C" with C existential. Recommendation: the literal sum.
2. **∇ of a one-form.** Componentwise, (∇_{B,i} u)_j = ∇_{B,i} u_j, with the one-form norm of
   L2601 (consistent with R-021 (8))?
3. **Range of T.** Any T > 0? With T ≤ 0 ℐ_T collapses to 𝒞^{−κ} × 𝒞^{−κ}. In items (ii) of the
   theorems, is t_{m+1} > t_m intended (t_{m+1} = t_m + τ_{m+1}, L13660)?
4. **Curvature norms.** ‖t^{(1+κ)/2} F_B‖ with the two-form norm |Q| (L2606, `twoFormNorm`) and
   ∇^*F with the one-form norm, as in the approved `hF`/`hDF` of A-008?
5. **"With initial data A₀."** B ∈ C⁰_t𝒞^{−κ}([0, T]) with B(0) = A₀, i.e. B(t) → A₀ in 𝒞^{−κ},
   as R-021 (2) ruled for the propagators?
6. **Explicit membership.** Keep A₀, Φ₀ ∈ 𝒞^{−κ} as explicit conjuncts (redundant given the C⁰
   conditions when T ≥ 0, but literal), as separate components rather than 𝒞^{−κ}(𝔤² × V)?
7. **Witness flow and value ⊤.** Is the norm in ℐ_T relative to the ℐ_T witness B (R-021 (1))
   acceptable, with value ⊤ when no propagation exists?
8. **ℐ_T = ℐ_1 (the Remark).** Should it become a frozen theorem? `main:def-invnorm` (L1929)
   relies on it. Alternative: define invnorm directly through ℐ_1, which moves the Remark into the
   existence half of `lemma:invnorm-well-def`. (ℐ_1 ⊆ ℐ_T for T ≤ 1 by restriction; only ⊇
   needs Rad92.)
9. **"The" flow for U4.** The noise approximations and SYMH-ε use "the" B from ℐ_T (L1692).
   Freeze an ∃!-flow theorem (uniqueness is L6325–6331 under the 2-D equivalence of the ∇F and
   ∇^*F bounds), or let those statements quantify over witnesses?
10. **(Later, item 16.)** Is "Ψ_s(A⁺)" in the global norms "the" smooth flow from A⁺ (needs an
    ∃! theorem, Rad92), or relative to a given flow?
