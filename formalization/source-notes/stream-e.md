# Noise approximations and SYMH-ε: source notes (Stream E, #20)

Status: research notes, 2026-11-18, Stream E orchestrator session (the lead orchestrator, claimed at
Sky Cao's request; R-026). Evidence only: nothing here is approved or frozen. Source passages read
against the pinned source (sha256 `ab21a814…e96b7c`); the Lean sketches in §4 were elaborated in a
scratch probe against the frozen library at `main` = `2cf427c` (probe deleted). Design items refer
to `formalization/PHASE2-DESIGN.md`: 11 (noise approximations ξ_{B,ε}, ζ_{B,ε}) and 13 (SYMH-ε and
its solution map 𝒮_{T,ρ,ε}). Rulings in force: R-008, R-014, R-015, R-018, R-021 (1), (5), (6),
R-027.

Proposed scope: one layer (**E1**), one candidate, containing

- the pairing of a vector-valued distribution with an operator-valued smooth kernel, and the
  pathwise noise integral (R-015);
- ξ_{B,ε}, ζ_{B,ε} relative to given kernels 𝔮, 𝔭 (predicate form, Q2–Q4);
- the covariant codifferential ∇_A^* on one-forms (not frozen yet);
- the SYMH-ε solution predicate and its uniqueness theorem (`DRAFT_SORRY`; R-014).

`main:lem-gauge-covariance` (L1723–1730) and the stochastic objects of the local theory
(L1855–1868) are not in the definitional closure of the two main theorems and are not proposed.

## Key findings

1. **The equation is consistent in its two forms.** The invariant form (L1709–1711) and the
   coordinate form (L7698–7700) agree if ∇_A^* C := −Σ_j ∇_{A,j} C_j on one-forms: then
   −∇_A∇_A^*(A−B) = ∇_A^k ∇_A^j (A−B)_j and (∇_A^*(A−B))Φ = −(∇_A^j(A−B)_j)Φ, and
   −∇_A^*F_A = ∇_{A,j}F_A^{jk} matches the frozen `covDivCurvature` (L2632). The action of the
   𝔤-valued function ∇_A^*(A−B) on Φ is ρ_*. The ∇_A^* on one-forms is **not frozen** (only the
   two-form version `covDivCurvature` is); E1 has to freeze it.
2. **The noise integral is not obviously pathwise near s = 0.** ξ_{B,ε}(t,x) =
   ∫_0^t ds ∫ dy ρ′_ε(t−s) 𝔮_B(s,y;t,x) ξ(s,y). Since ρ = 0 on [0,1], ρ′_ε(t−s) vanishes for
   t − s ≤ ε², so the kernel never sees the diagonal s = t, and ξ_{B,ε}(t) = 0 for t ≤ ε². For
   t ≥ 2ε² the s-range [t−2ε², t−ε²] stays away from 0, the kernel is smooth there, and the
   pathwise integration by parts of R-015 is unproblematic. **For ε² < t < 2ε² the s-range
   reaches s = 0,** where B is only 𝒞^{−κ}: 𝔮_B is not defined at s = 0 (R-021 (5)), and its
   plain y-derivatives (needed to pair with the distribution W(s)) may blow up as s ↓ 0 because
   B(s) does. This is the design point R-021 (6) left open. The paper itself only ever estimates
   these integrals with Itô's isometry for a deterministic background (e.g. L11648), i.e. as Wiener
   integrals. See Q2.
3. **Improper pathwise integral (proposal).** Define ∫_r^t K dW for r > 0 pathwise by parts
   (the kernel is smooth on [r, t]), and let ξ_{B,ε}(t,x) be its limit as r ↓ 0. For a
   deterministic background (or one independent of the noise, the situation of the global
   iteration, R-021 (6)), the limit should exist almost surely: for each r the pathwise integral
   equals the Wiener integral over [r, t] a.s., r ↦ ∫_r^t K dW is a continuous backward
   martingale, and ∫_0^t ‖K(s)‖²_{L²_y} ds < ∞ (|ρ′_ε| ≲ ε^{−2}, t − s ≥ ε²), so Doob's
   inequality gives a.s. convergence. Simultaneous existence for all (t, x) needs a
   Kolmogorov-type argument. **Not checked in detail; for the audit.**
4. **SYMH-ε is deterministic near t = 0.** Because ξ_{B,ε} = ζ_{B,ε} = 0 on [0, ε²], the
   solution starts as the deterministic DeTurck-modified YMH flow from the rough data (A₀, Φ₀).
   Its uniqueness in a class of rough-data solutions is the same kind of question as the
   uniqueness of the YM flow from 𝒞^{−κ} data, which the paper handles only with weighted bounds
   (`lemma:ymgf-low-regularity-uniqueness`, remark L6334–6338) and R-022 froze with such bounds
   (`IsInitialClassFlow`). The paper's "the unique solution … provided it exists" (L1716) does
   not name the class. See Q7.
5. **ρ′_ε is only evaluated at t − s ≥ 0** in the integral (s ≤ t), as Stream C's audit F6
   requires; the pathwise formula below only evaluates the kernel at s ∈ [r, t].
6. **Wiring with the frozen layers works** (probe): kernels `IsCovHeatKernelCurv S S.bracket T B q`
   (q : … → `OneFormVal 𝔤 →L[ℝ] OneFormVal 𝔤`) and `IsCovHeatKernel (coeLM ∘ ρStar) T B p`
   (p : … → `V →L[ℝ] V`); the 𝒴-valued noise of layer 3 split into its 𝔤²- and V-components;
   Stream C's `bil`, `renormA S ρ ε : 𝔤 →ₗ[ℝ] 𝔤`, `renormPhi S ρ ε : V →ₗ[ℝ] V`, `rhoEps`.

## 1. Transcription

**Noise approximations** (`main:def-gauge covariant-approximation-space-time-white-noise`,
L1692–1701; repeated L7671–7677). Let T > 0, B a YM gradient flow as in ℐ_T (L1650–1658),
ρ ∈ 𝒫, ε ∈ 2^{−ℕ₀}. On [0, T]:

- ξ_{B,ε}(t,x) := ∫_0^t ds ∫_{𝕋²} dy ρ′_ε(t−s) 𝔮_B(s,y;t,x) ξ(s,y),
- ζ_{B,ε}(t,x) := ∫_0^t ds ∫_{𝕋²} dy ρ′_ε(t−s) 𝔭_B(s,y;t,x) ζ(s,y),

with 𝔭_B, 𝔮_B the covariant heat kernels (`kernel:def-kernels`, frozen A-008) and ρ′_ε the
derivative of ρ_ε (R-027 (5)). L1703 claims g•ξ_{B,ε} = (g•ξ)_{g•B,ε} for smooth gauge g; L7682 states it
as an equality in law. Neither is needed for the theorems.

**SYMH-ε** (`main:eq-SYMH-eps`, L1705–1715). With renormalisation constants C^A ∈ End_G(𝔤),
C^Φ ∈ End_G(V) ("for now … entirely arbitrary", L1706):

- ∂_t A_ε = −∇_{A_ε}^* F_{A_ε} − ∇_{A_ε}∇_{A_ε}^*(A_ε − B) + 𝐁(Φ_ε ⊗ ∇_{A_ε}Φ_ε) + C^A(A_ε − B) + ξ_{B,ε},
- ∂_t Φ_ε = Δ_{A_ε}Φ_ε + (∇_{A_ε}^*(A_ε − B))Φ_ε − |Φ_ε|²Φ_ε + C^Φ(Φ_ε) + ζ_{B,ε},
- A_ε(0) = A₀, Φ_ε(0) = Φ₀,

the mass term absorbed in C^Φ (L1715). Coordinate form L7696–7703 (Finding 1). B is the YM flow
from A₀ and does not depend on ε (L7704).

**Solution map** (`main:eq-data-to-solution`, L1716–1720): "the unique solution (A_ε, Φ_ε) of
SYMH-ε on [0, T], provided that it exists", written 𝒮_{T,ρ,ε}(A₀, Φ₀, ξ, ζ; C^A, C^Φ).

## 2. Uses in the definitional closure

- Item (i) of `thm:global_soft` (L1943) and `thm:global_hard` (L2232): on (t_m, t_{m+1}], (A, Φ) is
  the limit in C⁰_t𝒞^{−κ}_x of the SYMH-ε solutions, with the renormalisation constants of
  `main:def-renormalization-constant` (L1792). Under R-008: for every ρ ∈ 𝒫, a.s., started from
  (A(t_m+), Φ(t_m+)), background the YM flow from A(t_m+), noise `shiftNoise W t_m`; ε along
  2^{−k} (R-027 (3)). The background and the kernels are then random and 𝓕_{t_m}-measurable,
  which is why the noise integral must be pathwise (R-015, R-021 (6)).
- `main:thm-covariant-local` (L1795–1814) uses the same objects; it is not a target.

## 3. Questions for the authors

**Q1 — Scope.** One layer E1 as listed above (pairing, pathwise integral, ξ_{B,ε}, ζ_{B,ε},
∇_A^*, SYMH-ε predicate, uniqueness theorem); the gauge-covariance lemma and the stochastic
objects left out. *Recommendation:* yes.

**Q2 — Meaning of the noise integral near s = 0** (Findings 2, 3). Options:
- **(A)** *Improper pathwise integral* (recommended): for 0 < r ≤ t,
  ∫_r^t K(s) dW(s) := ⟪W(t), K(t)⟫ − ⟪W(r), K(r)⟫ − ∫_r^t ⟪W(s), ∂_sK(s)⟫ ds with
  K(s)(y) = ρ′_ε(t−s) 𝔮(s,y;t,x) and ⟪·,·⟫ the pairing of §4, and ξ_{B,ε}(t,x) is the limit as
  r ↓ 0. Pathwise in ω and needs no stochastic calculus. Its a.s. existence is a theorem, owed
  later (Finding 3).
- **(B)** *Lebesgue integral over (0, t)* of −⟪W(s), ∂_sK(s)⟫. It is shorter, but Lean's
  integral gives a junk 0 when the integrand is not integrable, and integrability near s = 0 is
  exactly what is unclear.
- **(C)** *Wiener integral.* This matches the paper's estimates, but it is defined only a.s. and
  only for a deterministic or independent background, it needs stochastic integration (not in
  Mathlib), and it contradicts R-015.
- **(D)** Something else, if the authors know that the pathwise integral over (0, t] converges
  absolutely (e.g. from the covariant kernel bounds of `main:thm-pointwise-kernel`).

**Q3 — ξ_{B,ε} as a predicate.** With (A) the natural form is a predicate
"ξε is the noise approximation of (ρ, ε, 𝔮, W)": for every t ∈ (0, T] and x, the integrals over
[r, t] converge to ξε(t, x) as r ↓ 0. Limits are unique, so uniqueness is automatic. *Question:*
also freeze an existence theorem (`DRAFT_SORRY`), e.g. "for a cylindrical Wiener W and a
deterministic flow B, almost surely the limits exist for all (t, x)"? Or leave existence to the main
theorems, which must assert it anyway for their random backgrounds (R-014)? *Recommendation:*
leave it to the main theorems; a deterministic-B theorem would not be the version they use.

**Q4 — Kernels as arguments.** ξ_{B,ε}, ζ_{B,ε} are defined relative to given kernels 𝔮, 𝔭.
The statements quantify over all kernels satisfying the frozen predicates
`IsCovHeatKernelCurv`/`IsCovHeatKernel` for the flow B on [0, T] (R-014, as for the propagators,
R-021 (1)). *Recommendation:* yes.

**Q5 — Noise interface.** The definitions take a single noise path w : ℝ → 𝒟′ (no ω). SYMH-ε
takes the two forcings ξε, ζε as functions. The theorems plug in the 𝔤²- and V-components of
`shiftNoise W t_m ω`. *Recommendation:* yes; one 𝒴-valued noise, as in layer 3 (R-018 D1).

**Q6 — Parameters.** All definitions for every real ε and every function ρ (as R-027 (3)); the
restriction to ρ ∈ 𝒫 and ε = 2^{−k} is made in the theorems. ξ_{B,ε} defined for t ∈ (0, T]
(its value at t = 0 is irrelevant to a solution on (0, T]). *Recommendation:* yes.

**Q7 — Solution class of SYMH-ε and its uniqueness theorem** (Finding 4). Proposal: (A_ε, Φ_ε)
is C^∞ on (0, T] × 𝕋² and solves the equations at interior times (as `IsYMFlowOn`), and extends
to C⁰_t𝒞^{−κ}_x on [0, T] with value (A₀, Φ₀) (as `IsYMFlowFrom`). *Question:* in which class do
you claim uniqueness? Options:
- (a) this minimal class;
- (b) plus weighted bounds, e.g. sup_{t ≤ T} t^{κ/2}‖Φ_ε(t)‖_{L^∞} < ∞ and a bound on
  A_ε − B, by analogy with ℐ_T and R-022;
- (c) the class of the local theory's solution spaces (`local:def-solution-space`), which would
  need much more frozen material.

The uniqueness theorem would be frozen `DRAFT_SORRY` (R-014). The main theorems then say "every
solution in the class converges", so a smaller class makes that claim weaker. *Recommendation:*
(b), with the exact weights chosen by the authors.

**Q8 — Renormalisation constants and mass.** The predicate takes arbitrary linear maps
C^A : 𝔤 →ₗ 𝔤 and C^Φ : V →ₗ V (as L1706). G-covariance is not part of the predicate. The mass is
inside C^Φ (L1715; Stream C's `renormPhi` already contains −m). The theorems plug in
`renormA S ρ ε`, `renormPhi S ρ ε`. *Recommendation:* yes.

**Q9 — Background.** The predicate takes the background B as an argument, with no condition on
it. The theorems supply the ℐ_T witness flow (`IsInitialClassFlow S κ T A₀ B`), and the same B
enters the kernels. *Recommendation:* yes.

**Q10 — No solution map 𝒮.** Following R-014, 𝒮_{T,ρ,ε} is not defined as a function; statements
use the predicate plus the uniqueness theorem. *Recommendation:* yes.

### Author answers (Sky Cao, 2026-11-18; ruling R-028, GitHub trace on the source-notes PR)

- Q1, Q4, Q5, Q6, Q8: "sounds good" (recommendations accepted).
- Q10: no solution map; after the discussion of whether the main theorems should also claim
  uniqueness (options: (1) "a solution exists and every solution converges" plus the separate
  uniqueness theorem; (2) "exactly one solution exists and it converges" plus the separate
  theorem; (3) (2) without the separate theorem, which would amend R-014), Sky Cao: "10: let's go
  with option 1."
- Q9: after the explanation (the main theorems supply B as the ℐ_T flow from A(t_m+), quantified
  as "every B with `IsInitialClassFlow`", as in R-024; the uniqueness theorem takes it as a
  hypothesis), Sky Cao: "9: sounds good."
- Q7: Sky Cao: "I don't think any weights are needed on A_ε − B, since B already contains the rough
  initial data. The weighted bound for Φ_ε looks good." So the class is the minimal one plus
  sup_{t ∈ (0,T]} t^{κ/2}‖Φ_ε(t)‖_{L^∞} < ∞. Asked whether "no weights" means no condition on
  A_ε − B (i) or the unweighted bound sup_{t ∈ (0,T]} ‖A_ε(t) − B(t)‖_{L^∞} < ∞ (ii; recommended:
  C_ε = A_ε − B is heuristically O(t^{1/2−κ}), and a bounded C_ε keeps the uniqueness theorem
  away from rough-data solutions), Sky Cao: "Yes, please record (ii)." **Class:** C^∞ on
  (0, T] × 𝕋², equation at interior times, C⁰_t𝒞^{−κ}_x extensions with values (A₀, Φ₀),
  sup_{t ∈ (0,T]} t^{κ/2}‖Φ_ε(t)‖_{L^∞} < ∞ and sup_{t ∈ (0,T]} ‖A_ε(t) − B(t)‖_{L^∞} < ∞
  (pointwise norms: `OneFormVal` norm for A_ε − B, the V norm for Φ_ε).
- Q2: discussion. Sky Cao asked whether the localisation ρ′_ε(t−s) lets one pay powers of ε^{−1}
  for derivatives on the kernel. It does for the diagonal s = t but not at s ↓ 0: by
  `prop:qB-mixed-derivatives-ptwise-bounds` (L4734–4742), each source derivative ∇_y^† costs
  min(s, t−s)^{−1/2}, so ⟪W(s), ∂_sK(s)⟫ is only bounded by about s^{−1−O(κ)}, which is not
  integrable at 0. Option (B) is therefore not justified by the paper's estimates. Sky Cao pointed
  to that proposition. The loss sits in the choice T₁ = r₀ in its proof (L4891), i.e. the weight
  (T₁ − t)^{k/2} of `lemma:time-reversal-higher-regularity` (L4802–4826). That weight is calibrated
  to the critical 𝔉 norms; under the subcritical bound for ℐ_T flows (curvature ≲ s^{−(1+κ)/2})
  it is lossy. **Possible proof route (not needed for the definition):** apply the lemma with
  T₁ ≈ 2r₀, use ‖∇^{(j)}F(s)‖_∞ ≲ s^{−(1+j+κ)/2} (a subcritical analogue of
  `lemma:curvature-pointwise-in-time-bound`, to be proved), and replace the crude factor
  (1 + 𝔉^{trep}_m)^m by the products ∏ 𝔉_{j_i}, Σ j_i ≤ m, that the induction produces. That
  should give a loss of about s^{−(m−1+κ)/2} per m source derivatives (immediate for m = 1:
  s^{−κ/2}), which would make the integral of option (B) absolutely convergent a.s. Under option
  (A) this is only a proof tool: the improper limit equals that integral whenever it converges.
  Sky Cao: "Let's just go with (A) for question 2 and (b) for question 3." **Decision:**
  ξ_{B,ε}, ζ_{B,ε} are the improper pathwise limits r ↓ 0 of the integrals by parts over [r, t]
  (option A). Their a.s. existence (for a background independent of the shifted noise) uses
  only the m = 0 kernel bound and a backward-martingale argument; it is owed in the proofs,
  together with the identification with conditional Wiener integrals (R-021 (6)).
- Q3: (b). ξ_{B,ε}, ζ_{B,ε} enter as the predicate `IsNoiseApprox` (limits are unique, so no
  uniqueness theorem is needed). Existence of the forcings is asserted inside the main theorems,
  next to the existence of the ε-solutions; no separate existence theorem is frozen in E1.

All of Q1–Q10 are answered: ruling **R-028** (reserved on #11).

**Note for the theorem stage (not to decide now).** Item (i) needs explicit existence of the
ε-solutions on the whole interval (R-014): for all ε = 2^{−k}, or for all sufficiently small ε,
on an event of full probability? `local:prop-main` (L9218–9229) gives existence for all ε on the
event of `main:thm-covariant-local`.

## 4. Lean design sketches (elaborated in a scratch probe; not candidates)

Names provisional. All elaborate against `main` = `2cf427c`.

- `pairKernel (u : TestDual E) (K : Torus2 → E →L[ℝ] E) : E` = Σ_{a,b} ⟨u(k_{ba}), e_a⟩ e_b with
  k_{ba}(y) = ⟨e_b, K(y) e_a⟩ in `stdOrthonormalBasis ℝ E`, i.e. "∫ K(y) u(y) dy". A matrix entry
  that is not a test function gives the junk value 0 (`dite`). On the domain the entries are smooth
  (𝔮, 𝔭 are jointly C^∞ on {0 < s < t ≤ T}). The audit must check that the junk branch is never
  reached there, and basis independence is a lemma (cf. `casimir_basis_indep`).
- `pathIntegral w K r t := pairKernel (w t) (K t) − pairKernel (w r) (K r) −
  ∫ s in r..t, pairKernel (w s) (fun y => deriv (fun s' => K s' y) s)`. The first term vanishes,
  since K(t) carries the factor ρ′_ε(0) = 0.
- `IsNoiseApprox ρ ε T q w ξε : Prop := ∀ t ∈ Set.Ioc 0 T, ∀ x, Tendsto (fun r => pathIntegral w
  (fun s y => deriv (rhoEps ρ ε) (t - s) • q s y t x) r t) (𝓝[>] 0) (𝓝 (ξε t x))`; used with
  q := 𝔮 and w := the 𝔤²-component, and with q := 𝔭 and w := the V-component.
- Components of the 𝒴-valued noise: `(LinearMap.fst ℝ (OneFormVal 𝔤) V ∘ₗ
  (WithLp.linearEquiv 2 ℝ (OneFormVal 𝔤 × V)).toLinearMap) ∘ₗ u` (and `snd`).
- `covCodiff act A C x : E := −∑ j, covD act A j (fun y => C y j) x` (∇_A^* on one-forms).
- Right-hand sides, transcribed from L1709–1710:
  `−covDivCurvature S A x − toLp (fun k => covD S.bracket A k (covCodiff S.bracket A (A − B)) x)
  + toLp (fun k => bil S (Φ x ⊗ₜ covD (coeLM ∘ ρStar) A k Φ x)) + toLp (fun k => CA ((A x − B x) k))
  + ξε x`, and `covLap (coeLM ∘ ρStar) A Φ x + ρStar (covCodiff S.bracket A (A − B) x) (Φ x)
  − ‖Φ x‖² • Φ x + CΦ (Φ x) + ζε x`.
- `IsSYMHEpsSol S κ T A₀ Φ₀ B CA CΦ ξε ζε A Φ`: C^∞ on (0, T] × 𝕋² (both fields), `HasDerivAt`
  in t at interior times, and C⁰_t𝒞^{−κ}_x extensions with values A₀, Φ₀ at 0 (minimal class of
  Q7; the weights of Q7 (b) would be added here).
- Wiring check (elaborates): `IsCovHeatKernelCurv S S.bracket T B q ∧ IsCovHeatKernel (coeLM ∘
  ρStar) T B p ∧ IsNoiseApprox ρ ε T q (noiseConn ∘ w) ξε ∧ IsNoiseApprox ρ ε T p (noiseHiggs ∘ w)
  ζε ∧ IsSYMHEpsSol S κ T A₀ Φ₀ B (renormA S ρ ε) (renormPhi S ρ ε) ξε ζε A Φ`.

## 5. Pitfalls (for the drafts and the audit)

- The `rfl` bracket check (Playbook): the right-hand sides are sums with `−`; check them against
  the fully bracketed source formulas by `rfl`, and evaluate them on a concrete example.
- Junk values: `pairKernel`'s `dite`, `deriv` of a non-differentiable function, and the interval
  integral of a non-integrable function all give 0. The audit must show none of these is reached
  on the domain, or that it is harmless there.
- ρ′_ε at negative arguments: `IsNoiseApprox` evaluates `deriv (rhoEps ρ ε) (t − s)` only for
  s ∈ [r, t] once r < t. For r ≥ t the filter 𝓝[>] 0 eventually excludes this case when t > 0.
- Orientation of the kernel: 𝔮(s, y; t, x) maps the value at the source point (s, y) to the target
  point (t, x), the operator acting on ξ(s, y) (L1696). `pairKernel` applies K(y) to u(y).
- The 𝒴-valued noise of layer 3 has covariance (t − s)⟨Φ, Ψ⟩_{L²(𝕋²;𝒴)} with Lebesgue measure on
  [0, 2π)² (`IsCylindricalWiener`). The theorems use its components; no new normalisation enters
  here.
