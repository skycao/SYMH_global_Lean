# Covariant heat kernels and propagators: source notes (Stream A, issue #21)

Status: research notes, 2026-11-16, session 7. Evidence only: nothing here is approved or
frozen. Source reading by an Opus research agent, Mathlib search by a Sonnet research agent,
both briefed by the orchestrator; key claims spot-checked by the orchestrator against the
pinned source (L1108, L1693, L6243, L6325–6331, L6334–6338). Pinned source sha256
`ab21a814…e96b7c` (matches `AGENTS.md`).

Macro key: `\genV` = **W** (a general space with an orthogonal representation, L807); `\V` =
**V** (the Higgs space, L806); `\fp,\fq` = 𝔭, 𝔮 (L778–779); `\covHolder{…}` = 𝒞_{…} (L709);
`\initialclass` = ℐ (L176). "W" below is the source's general space, "V" the Higgs space.

## Key findings

1. **The paper never proves existence or uniqueness** of 𝔭_B, 𝔮_B, e^{sΔ_A}, e^{sΔ^F_A}; it
   appeals to "standard" theory (L4756, L4873, L6243, L1667, L6640). Every ∃! theorem required
   by R-014 is an obligation of the formalization.
2. **The propagator notation assumes "a unique Yang–Mills gradient flow B"** in
   C^∞((0,T]) with B(t) → A in 𝒞^{−κ} (L6230), but the paper proves uniqueness only in the
   class with ‖t^{1+κ/2}∇_B F_B‖_{L^∞} < ∞ (`lemma:ymgf-low-regularity-uniqueness`, L6325–6331)
   and calls the intrinsic result open (Remark L6334–6338). Recommendation: key the
   propagator predicates by the flow B, not by A (a deviation: question Q1).
3. **The kernels are used with backgrounds rough at time 0** (L1693: B from ℐ_T), outside the
   hypothesis of `kernel:def-kernels` (L1440: B smooth on [0,T]); the kernel's y-derivatives
   blow up as s ↓ 0 (L4739–4741), which matters for the pathwise noise integral of layer #11
   under R-015 (Q5, Q6).

## 1. Transcription

**The equations (L1440–1450).** "we fix a time T ∈ (0,1] and a smooth solution
B : [0,T] × 𝕋^d → 𝔤^d to the Yang–Mills gradient flow" (L1440). Then (L1442,
`eq:intro-covariant-heat-equation`) (∂_t − Δ_B)φ = G and (L1443,
`eq:intro-covariant-heat-equation-with-curvature`) (∂_t − Δ_B)ψ_i = 2(F_B)_i^{~ℓ} ψ_ℓ + H_i,
i ∈ [d]; φ, G are W-valued, ψ, H are W^d-valued (L1445; W carries an orthogonal representation
of G, footnote L1446). Component-free form (L1448) (∂_t − Δ_B)ψ = 2F_Bψ + H, with
(FX)_i = F_i^{~j} X_j (L1450). Restated in §4 (L4028–4034).

**`kernel:def-kernels` (L1453–1465).** "Let 𝔭_B(s,y;t,x;W) be the fundamental solution to
(L1442) and 𝔮_B(s,y;t,x;W^d) be the fundamental solution to (L1443), i.e., for
φ_s ∈ C^∞(𝕋^d,W) we have that φ(t,x) := ∫ dy 𝔭_B(s,y;t,x;W) φ_s(y) is the solution to (L1442) on
[s,T] with G = 0 and initial data φ_s", and likewise ψ(t,x) := ∫ dy 𝔮_B(s,y;t,x) ψ_s(y) "is the
solution to (L1443) with H = 0 and initial data ψ_s" ("on [s,T]" omitted, evidently by
analogy). "for any points (s,y),(t,x) ∈ [0,T]×𝕋^d satisfying s<t, 𝔭_B(…) ∈ End(W), while
𝔮_B(…) ∈ End(W^d)"; 𝔭_B is also viewed block-diagonally on W^d; 𝔭_B(t,x) := 𝔭_B(0,0;t,x).
Geometric reading: Remark `rem:geometric` (L1467–1471).

**`notation:linear-propagation` (L6229–6241).** "Let A ∈ 𝒞^{−κ}_x be a spatial connection
one-form, and let T > 0. **Suppose that there is a unique** Yang–Mills gradient flow
B ∈ C^∞_{t,x}((0,T]×𝕋²) such that B(t) → A in 𝒞^{−κ}_x as t ↓ 0. Given a (possibly
distributional) W-valued one-form u_0, **suppose that there is a unique solution** u to
(∂_t − Δ_B − 2F_B)u = 0, u(0) = u_0. Then for s ∈ (0,T], we let e^{sΔ^F_A}u_0 := u(s)."
Similarly e^{sΔ_A}v_0 := v(s) for (∂_t − Δ_B)v = 0, v(0) = v_0, v_0 a W-valued distribution.

**Remark after it (L6243).** "If A is smooth, then B exists uniquely and is smooth on
[0,∞)×𝕋², and by standard linear parabolic theory, for any α ∈ ℝ, u_0, v_0 ∈ 𝒞^α_x, s ≥ 0, the
terms … are well-defined." For genuinely distributional A: in this paper the quantities
M_0, M_1 of `lemma:ymgf-approximate-coulomb-gauge` are always finite, so B satisfies the
time-weighted L^∞ estimate, and "using standard parabolic theory" the terms are well-defined for
u_0, v_0 ∈ 𝒞^{−κ}_x. Here M_0 = ‖t^{(1+κ)/2}F_B‖_{L^∞}, M_1 = ‖t^{1+κ/2}∇_B F_B‖_{L^∞}
(L6160–6161), and ‖t^{κ/2}B‖_{L^∞} ≲ ‖B(T)‖_{L^∞} + M_1 (L6166).

## 2. Objects used, and frozen status

| Object | Source | Status |
|---|---|---|
| ∇_{B,j} = ∂_j + act(B_j) on W-valued maps | L1052–1056 | **Frozen** `covD act A j φ x`; W = 𝔤: `act = S.bracket`; W = V: `act = (ContinuousLinearMap.coeLM ℝ).comp S.ρStar` (elaborates). |
| Covariant Laplacian Δ_A | L1108: "Δ_A = δ^{kℓ}∇_{A,k}∇_{A,ℓ} = ∇_A^ℓ∇_{A,ℓ}" | **Missing**: Δ_Aφ = Σ_j ∇_{A,j}(∇_{A,j}φ) (flat metric, L2598–2602). Also needed by SYMH-ε (#13, L1710). |
| Δ_B on W^d (one-forms) | L1443 | **Missing**: componentwise (rough Laplacian, not Hodge); the curvature term appears separately (compare L1838). |
| F_B acting on W^d | L1450; L4764–4766 | **Missing**, literal from frozen `curvature S A x i j : 𝔤`: (FX)_i = Σ_ℓ act(F_{iℓ}) X_ℓ; for W = 𝔤 this is [F_{iℓ}, X_ℓ] (matches L1838). |
| W^d | L1445, L2598–2602 | Frozen `OneFormVal W = PiLp 2 (Fin 2 → W)` is generic in W. |
| "W-valued one-form" in L6230 | | In the closure, e^{sΔ^F_A} acts only on 𝔤-valued one-forms (hard theorem (v)) and e^{sΔ_A} only on V-valued distributions; other W occur only in proofs (L13581, L13598). |
| YM flow B for kernels | L1440 (smooth on closed [0,T]); L4026 (§4: YM property "will not be needed") | Frozen `IsYMFlowOn S (Set.Icc 0 T) B`. |
| YM flow B for propagators | L6230 | Smoothness: `IsYMFlowOn S (Set.Ioc 0 T) B`; convergence B(t) → A in 𝒞^{−κ}: the "YM flow from rough data" predicate (design item #5), not yet frozen; the uniqueness hypothesis is problematic (§3, Q1). |
| Background in the closure | L1693 | B from ℐ_T: C⁰_t𝒞^{−κ} ∩ C^∞((0,T]), not smooth at 0 (Q5). |
| ∫ dy | L1456, L1460; L2579–2594 | Lebesgue measure on [0,2π)², mass (2π)²; equals frozen `volume` on `Torus2` (checked: `volume univ = ENNReal.ofReal (2π) ^ 2`), as in `IsRepresentedBy`. |
| \|𝔭_B\| | L4038–4040 (operator norm on W, resp. W^d) | Supports value type `W →L[ℝ] W` (§6e). |

## 3. Function class, initial condition, uniqueness

**Source.** Kernels: only "is the solution … on [s,T] … with initial data φ_s", smooth data,
smooth B on [0,T] (L1454–1461). Propagators: only "suppose that there is a unique solution u"
with "u(0) = u_0" for possibly distributional data, no topology given (L6230–6239). "the
second time variable in any heat kernel will always be greater than or equal to the first"
(L2594); values asserted only for s < t (L1462). Outside the closure: "(∂_t − Δ_B − 2F_B)𝔮_B = 0,
𝔮_B(0) = δ_0 Id" (L5565); uniqueness with δ data used at L5697.

**Interpretation (research agent).** For smooth data and B smooth on [s,T], classical solutions
C^∞ on [s,T]×𝕋²; uniqueness by the energy method (d/dt‖φ‖² = −2‖∇_Bφ‖², skew-symmetry,
cf. L4093). The kernel is then determined on {s<t} only if it is regular in y (otherwise only
a.e., which would make ξ_{B,ε} ill-defined, since distributions cannot be paired with a.e.
classes); so the predicate must carry kernel regularity (continuity at least; smoothness on
{s<t} is true and is what #11 needs).

**Existence and uniqueness in the paper:** nowhere proved — L4756 ("By standard
considerations"), L4873 (semigroup property used), L6243 ("standard linear parabolic theory"),
L1667, L6640 ("a standard parabolic well-posedness argument"); no literature citation for
existence (BC24 is cited only for estimates, L1506, L1542).

**"Suppose that there is a unique …" (R-014 makes it explicit), three occurrences:** (1) the
unique YM flow from rough A (L6230) — uniqueness proved only under the bound of L6326
(in d = 2, |∇^*F| = |∇F|, so the ℐ_T bound on ∇^*_B F_B (L1655) is the same class), the
intrinsic version open (L6338); (2) the unique solution u (L6230); (3) the unique solution v
(L6236). The remark L6243 asserts existence for 𝒞^{−κ} data only when M_0, M_1 < ∞, which is
what ℐ_T provides (L1654–1655).

**Initial condition for distributional data:** not stated. Candidates: (i) v(t) → v_0 in
𝒞^{−κ} (class C⁰_t𝒞^{−κ}_x([0,T]) ∩ C^∞((0,T]), as for B in ℐ_T, L1653, L6156, L6326);
(ii) convergence in distributions; (iii) either plus a weighted bound such as
sup_t t^{κ/2}‖v(t)‖_{L^∞} < ∞. For smooth B, (ii) already gives uniqueness (duality with smooth
backward solutions). For rough B the research agent could not settle uniqueness in (i) or (ii):
the duality argument needs bounds on the backward solution near s = 0, and the paper's
mixed-derivative bound degenerates there (factor min(s_0, t_0−s_0)^{−m/2}, L4739–4741; infinite
at s_0 = 0, L4859). Remark L7175 suggests (i) as the authors' habit. (Q2, Q3.)

## 4. Uses in the definitional closure of `thm:global_soft` / `thm:global_hard`

| # | Use | Object, W, background | What the use needs |
|---|---|---|---|
| U1 | ℐ_T (L1650–1658): "‖Φ_0‖_{𝒞_{A_0,T}^{−κ}} < ∞", in both theorems with T = t_{m+1} − t_m (L1944, L2233) | e^{sΔ_{A_0}}Φ_0; W = V; A_0 rough; B the ℐ_T witness flow | Via `defn:covariant_Holder` (L6247–6256), k = 1: sup_{s∈(0,T]} (s^{(κ+m)/2} ∧ 1)‖∇^{(m)}_{B(s)} e^{sΔ_{A_0}}Φ_0‖_{L^∞}, m ∈ {0,1}. Values for s ∈ (0,T] only. L6249 defines the norm only "for u_0 such that e^{sΔ}u_0 is well-defined": an implicit existence claim. |
| U2 | `main:def-invnorm` (L1928–1933), soft theorem item (iii) | "Let Ψ(s) be **the solution** to (∂_s − Δ_{B(s)})Ψ(s) = 0 with initial datum g•Φ_0" = e^{sΔ_{g•A_0}}(g•Φ_0), T = 1, W = V, rough background | Only ‖Ψ(s)‖_{L^∞}, s ∈ (0,1]. Well-definedness: `lemma:invnorm-well-def` (L6622–6641), uniqueness by "a standard parabolic well-posedness argument" (L6640). |
| U3 | Hard theorem (v) (L2243–2247), via `defn:covariant_Holder_global` (L13363–13373) | e^{sΔ^F_{A^+}}A^- (W = 𝔤, one-form), e^{sΔ_{A^+}}Φ^- (W = V); **A^+ smooth** (L13365); B the YM flow from A^+ (L13271), smooth on [0,∞) | Values for s ∈ (0, (T^{(1)} ∧ T^{(2)})(A^+)], m ≤ 1. Classical theory applies. |
| U4 | ξ_{B,ε}, ζ_{B,ε} (L1692–1701) → SYMH-ε (L1709–1711) → item (i) of both theorems (R-008) | 𝔮_B (W = 𝔤) against ξ, 𝔭_B (W = V) against ζ; B the ℐ_T witness, **rough at 0** | 𝔮_B(s,y;t,x) for 0 ≤ s < t ≤ T; ρ'_ε is supported in [ε², 2ε²] (L1682–1688), so t − s ≥ ε² and the diagonal is never used; s = 0 only on a null set. Pathwise integration (R-015) needs C¹ in s, smooth in y on 0 < s < t, and control as s ↓ 0, where y-derivatives blow up (L4739–4741). Q6. |

Outside the statement closure (do not add): propagators of stochastic objects (L2060–2062,
L2076, L2198–2199; the modified decomposition is existentially quantified in
`thm:global_hard`); L1869–1872; Duhamel operators (L1885–1891); gauge covariance of 𝔭_B, 𝔮_B
(L1749) is a theorem.

**Consequences.** The kernel must be pinned on {0 < s < t ≤ T} for ℐ_T backgrounds, on
{0 ≤ s < t ≤ T} for B smooth on [0,T]; no use needs t = s or s > t. The propagators must be
pinned only for s ∈ (0,T], from initial time 0, with T fixed per use.

## 5. Dimension

`kernel:def-kernels` and §4 are for general d ≥ 2 (L1438, L4024); every use in the closure is on
𝕋² (L1696–1697, L6230, L13363, L1929–1931, L1652). So d = 2 throughout, W^d = `OneFormVal W`
(R-013, frozen `Torus2`).

## 6. Design options (R-014)

The Lean sketches below elaborated against frozen layers 1–2 in a scratch check by the research
agent. They are shapes, not drafts.

**(c) Shared solution predicate** (mirrors `IsYMFlowOn`):
```lean
covLap act A φ x := ∑ j, covD act A j (covD act A j φ) x                     -- L1108
curvAct S act A x X := toLp 2 fun i => ∑ l, act (curvature S A x i l) (X l)  -- L1450
IsCovHeatSolOn (L : ℝ → (Torus2 → E) → Torus2 → E) (J : Set ℝ) (φ : ℝ → Torus2 → E) :=
  ContDiffOn ℝ ⊤ (fun q : ℝ × (Fin 2 → ℝ) => φ q.1 (torusProj q.2)) (J ×ˢ univ) ∧
  ∀ t ∈ interior J, ∀ x, HasDerivAt (fun r => φ r x) (L t (φ t) x) t
```
The componentwise Laplacian on `OneFormVal W`: `toLp 2 fun i => covLap act A (fun y => ψ y i) x`
(easier to audit than a lifted `act`).

**(a) Kernel predicate**, parametrized by a time set I (I = `Icc 0 T` for smooth B, `Ioc 0 T`
for ℐ_T backgrounds):
```lean
IsCovHeatKernelOn act I B p :=
  ContinuousOn (fun q => p q.1 q.2.1 q.2.2.1 q.2.2.2) {q | q.1 ∈ I ∧ q.2.2.1 ∈ I ∧ q.1 < q.2.2.1} ∧
  ∀ s ∈ I, ∀ φs, ContDiff ℝ ⊤ (φs ∘ torusProj) →
    ∃ φ, IsCovHeatSolOn (fun t => covLap act (B t)) (I ∩ Ici s) φ ∧ φ s = φs ∧
      ∀ t ∈ I, s < t → ∀ x, φ t x = ∫ y, p s y t x (φs y)
```
The literal "i.e." clause of L1454–1461, no δ-functions; "is **the** solution" becomes "**is a**
solution in the class" (the formula fixes φ; uniqueness of solutions is a theorem); the ∃ avoids
vacuity. Options: kernel regularity (joint continuity, the minimum for uniqueness, vs joint
smoothness on {s<t}, directly usable by #11); solution class (smooth on [s,T] vs C^∞ on (s,T] and
continuous at t = s). Reading I = (0,T] for ℐ_T backgrounds extends L1440 (Q5). No YM condition
is needed in the predicate (L4026); the ∃! theorem may assume `IsYMFlowOn`. A Friedman-style
alternative (PDE for p plus a δ-limit) needs End(W)-valued covariant derivatives: heavier, less
literal.

**(b) Propagators: defined directly, not through the kernels.** Through kernels,
e^{sΔ_A}v_0 = "v_0 paired with 𝔭_B(0,·;s,x)" needs the kernel at s = 0 (unavailable for rough
A), a new pairing of `TestDual W` with End(W)-valued test functions, and a consistency theorem.
Recommended shape, keyed by B (Q1):
```lean
IsCovHeatPropagation act κ T B v0 v :=           -- e^{sΔ}v0 = v s for s ∈ (0,T]
  IsCovHeatSolOn (fun t => covLap act (B t)) (Ioc 0 T) v ∧
  ∃ w : ℝ → TestDual W, IsContNegHolderOn (-κ) (Icc 0 T) w ∧ w 0 = v0 ∧
    ∀ t ∈ Ioc 0 T, IsRepresentedBy (w t) (v t)
```
(F-version: one-form operator, W replaced by `OneFormVal W`.) This is option (i) of §3, built
from frozen API only. Alternatives: ∀-form with `IsRepresentedBy` (as `IsGaugeActionConn`;
vacuity excluded only by a lemma); distributional convergence (κ-free, enough for U3, uniqueness
for rough B unclear); adding a weighted bound (may be needed for uniqueness with rough B;
overlaps the ℐ_T norm). ∃! theorems: P1 (smooth background, U3: `IsYMFlowOn S (Icc 0 T) B`,
v0 ∈ 𝒞^{−κ}); P2 (rough background, U1–U2: B as in ℐ_T — flow, C⁰_t𝒞^{−κ}, smooth on (0,T],
M_0 < ∞ and the ∇^*F bound — v0 ∈ 𝒞^{−κ}; the M_0, M_1 conditions are the source's own
(L6243), standing conditions available at every use site, not proof steps). State them for the
two concrete actions (bracket on 𝔤 one-forms, ρ_* on V); a generic-`act` version would need a
skew-symmetry hypothesis. Downstream U1 reads "∃ v, IsCovHeatPropagation … B Φ_0 v ∧
weightedNorm v < ∞", making L6249's implicit claim explicit.

**(d) Values off the domain.** The predicates pin p only on {s<t} ⊆ I² and v only on (0,T], so
a literal `∃! p` / `∃! v` is false. Options: (i) "∃ p, pred p" plus "pred p → pred p' → p = p'
on the domain" (faithful); (ii) a conjunct "p = 0 off the domain" (Mathlib-style junk
convention, not in the source); (iii) subtype domains (awkward). Q4.

**(e) Value type.** Recommended `W →L[ℝ] W` (and `OneFormVal W →L[ℝ] OneFormVal W` for 𝔮):
operator norm = the norm of L4038–4040; `ContDiff`/`ContinuousOn` and Bochner integrals of
`p s y t x (φs y)` work; adjoints (`ContinuousLinearMap.adjoint`, L4745) and composition
available; nothing lost vs End(W) in finite dimension. `Module.End ℝ W` has no norm instance;
matrices need a non-canonical basis. The block-diagonal view (L1462) is not needed in the closure.

**Note for #11.** R-015 integrates "kernels C¹/BV in time and smooth in space" by parts in time;
the boundary term at s = t vanishes (ρ'_ε = 0 near 0) and W(0) = 0, but for ℐ_T backgrounds
𝔮_B(s,·;t,x) loses uniform y-smoothness as s ↓ 0 (L4739–4741, L4859), so the formula needs a
limit δ ↓ 0 or another device.

## 7. Mathlib API (verified with `#check` against the pinned Mathlib)

- **Measure on 𝕋²:** `AddCircle.measureSpace` (`volume = ofReal T • addHaarMeasure ⊤`),
  `AddCircle.measure_univ`, `volume_pi`, `Measure.pi_univ`; instances `IsAddHaarMeasure`,
  `IsFiniteMeasure`, `CompactSpace`, `SecondCountableTopology` synthesize for `Torus2`;
  `volume_preserving_piFinTwo` (split into two circles); `AddCircle.integral_preimage`,
  `AddCircle.intervalIntegral_preimage`, `AddCircle.measurePreserving_mk` (circle integrals as
  interval integrals); `integral_add_right_eq_self` (translation invariance);
  `integral_prod`, `integral_integral_swap` (Fubini).
- **Operator-valued kernels:** `ContinuousLinearMap.integral_apply`,
  `ContinuousLinearMap.integral_comp_comm`, `Integrable.apply_continuousLinearMap`,
  `norm_integral_le_of_norm_le_const`, `Continuous.integrable_of_hasCompactSupport`.
- **Parametric integrals:** `continuous_parametric_integral_of_continuous`,
  `continuous_of_dominated`; `hasFDerivAt_integral_of_dominated_of_fderiv_le`,
  `hasDerivAt_integral_of_dominated_loc_of_deriv_le` (no `ContDiff` lemma for parametric
  integrals: smoothness must be iterated by hand).
- **Linear maps on W:** `LinearMap.toContinuousLinearMap` (finite dimension),
  `ContinuousLinearMap.le_opNorm`, `opNorm_comp_le`; `ContDiffOn.clm_apply`, `HasDerivAt.clm_apply`,
  `HasDerivAt.clm_comp`; `W →L[ℝ] W` is a Banach algebra (`NormedSpace.exp` applies).
- **Smoothness in (t,x):** `contDiffOn_infty`, `ContDiffOn.continuousOn`,
  `ContDiffOn.differentiableOn`, `hasDerivWithinAt_Ioi_iff_Ici`, `continuousWithinAt_Ioi_iff_Ici`,
  `HasDerivWithinAt.hasDerivAt`.
- **Uniqueness tools:** `ODE_solution_unique` (and `_of_mem_Icc_right/left`, `_univ`),
  `norm_le_gronwallBound_of_norm_deriv_right_le`,
  `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right` (cleanest for linear equations);
  `IsPicardLindelof` (ODE existence); operator exponentials only for constant coefficients.
- **Fourier / theta:** `fourier`, `fourierCoeff`, `fourierBasis`, `hasSum_fourier_series_L2`,
  `has_pointwise_sum_fourier_series_of_summable`, `fourierCoeffOn_of_hasDerivAt`;
  `jacobiTheta₂`, `jacobiTheta₂_functional_equation`, `integral_gaussian`.
- **Distributions:** Mathlib's `TestFunction` / `Distribution` live on open subsets of normed
  spaces, not on `AddCircle` or tori: the project's `TestDual` remains the carrier.
- **Gaps:** no heat equation, heat kernel, fundamental solution, covariant Laplacian,
  semigroup or maximum principle; no periodized Gaussian; no `fourierCoeff` derivative lemma on
  `AddCircle`; no PDE energy estimates (uniqueness needs a hand-written energy argument; Gronwall
  is the generic tool). Names that do NOT exist (do not rely on them): `MeasureTheory.integral_pi`,
  `ContinuousLinearMap.apply_integral`, `contDiff_parametric_integral`,
  `InnerProductSpace.laplacian`, `NormedSpace.hasDerivAt_exp_smul_const` (use the root-level
  `hasDerivAt_exp_smul_const`), `fourierCoeff_deriv`.

## Answers (ruling R-021, Sky Cao, 2026-11-16)

Q1 propagators relative to the given flow B; Q2 u(t) → u₀ in 𝒞^{−κ}; Q3 the weighted bounds as
stated and C⁰_t𝒞^{−κ}_x may be assumed; "standard parabolic theory" = expand Δ_B around Δ and
handle the extra terms by Schauder estimates (proof route); Q4 existence plus uniqueness on the
domain; Q5 𝔭_B(s,y;t,x), 𝔮_B(s,y;t,x) need only B on [s,t]; s = 0 is not needed in the closure
(orchestrator check: s = 0 occurs only in proofs — L1464 notation used from L4334, L5565, L7913,
L8694–8729 — and as a null set in the ds-integrals of L1696–1697; small s matters there only
for t < 2ε², since ρ'_ε(t−s) = 0 unless ε² ≤ t−s ≤ 2ε²); Q6 pathwise if possible (R-015;
the s ↓ 0 behaviour is a design point for layer #11; Sky Cao: the Itô/Wiener interpretation will
be needed in the global iteration scheme, which uses independence between the background
(𝓕_{t_m}-measurable) and the shifted noise on (t_m, t_{m+1}] — so the proofs will need a lemma
identifying the pathwise integrals a.s. with Wiener integrals with a frozen background,
conditionally on 𝓕_{t_m}; check Mathlib's stochastic-integration support before planning those
proofs); Q7 joint smoothness on {s<t}, solutions for
smooth data smooth on [s,T]; Q8 confirmed as stated. Full text in `RULINGS.md`, R-021.

## Questions for the authors (as asked)

1. **Q1 (B in the propagators).** L6230 assumes a unique YM flow in C^∞((0,T]) with B(t) → A in
   𝒞^{−κ}, but uniqueness is proved only under ‖t^{1+κ/2}∇_B F_B‖ < ∞ (L6326), the intrinsic
   version open (L6338). May the propagator be defined relative to a given flow B (in ℐ_T, the
   witness flow, unique in the bounded class) rather than relative to A?
2. **Q2 (meaning of u(0) = u_0).** For distributional u_0 (L6232, L6238; Ψ at L1929):
   convergence in 𝒞^{−κ} (u ∈ C⁰_t𝒞^{−κ}_x ∩ C^∞((0,T])), in distributions, or other?
3. **Q3 (uniqueness class for rough B).** In which class is "the unique solution" meant (L6230,
   L6236, L1929)? Is a weighted bound such as sup_s s^{κ/2}‖u(s)‖_{L^∞} < ∞ part of it? Which
   "standard parabolic theory" result is meant (L6243, L6640)?
4. **Q4 (domain).** Values only for s < t (L1462, L2594) and s ∈ (0,T] (L6234). Junk-value
   convention (e.g. 0) so that the ∃! theorems read literally, or existence plus uniqueness on
   the domain?
5. **Q5 (kernels for ℐ_T backgrounds).** L1693 uses 𝔮_B, 𝔭_B with B from ℐ_T (not smooth at
   t = 0), while L1440 assumes B smooth on [0,T]. Intended reading "for 0 < s < t ≤ T, the
   fundamental solution of B restricted to [s,T]"? Is the slice s = 0 needed anywhere (it is a
   null set in L1696–1697)?
6. **Q6 (ξ_{B,ε} near s = 0).** With a rough background the y-derivatives of 𝔮_B(s,y;t,x) blow
   up as s ↓ 0 (L4739–4741). How should ∫_0^t ds ∫ dy ρ'_ε(t−s) 𝔮_B ξ be read: Itô/Wiener
   integral, or pathwise with a limit δ ↓ 0? Bears on R-015 for layer #11.
7. **Q7 (kernel regularity).** Does "fundamental solution" include joint smoothness (or
   continuity) of 𝔭_B, 𝔮_B on {s<t}? Is the solution class for smooth data "smooth on
   [s,T]×𝕋²" or "classical on (s,T], continuous at t = s"?
8. **Q8 (time-dependent Laplacian).** Confirm Δ_B in L1442, L1443, L6232 means Δ_{B(t)} acting
   on φ(t) at each time, componentwise on W² for one-forms (L1443, L1838), with
   (F_Bψ)_i = Σ_ℓ act((F_B)_{iℓ}) ψ_ℓ, act = ad on 𝔤, ρ_* on V.
