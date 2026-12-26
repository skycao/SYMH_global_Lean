# Findings ledger (candidate source errata, ambiguities, deviations)

Each entry: ID, pinned location, quoted text, evidence, status
(`OPEN` / `CONFIRMED_ERRATUM` / `NOT_AN_ERROR` / `AUTHOR_RULED`, plus `RESOLVED in Lean` for an
implementation gap the Lean proof closes internally).
Repairs of the project's own Lean statements are not errata.

**State (2026-12-03).** All 442 frozen anchors are SEALED. No finding is open for Lean work.
- The six entries that were OPEN for implementation (F-002, F-78a, F-8c, F-7d-3, F-§5.3-dec,
  F-§11-prep) are resolved in Lean. Each status line below names the declarations.
- An independent read-only review traced each one to the sealed anchors it feeds, and the lead
  checked that the named declarations exist.
- The source-revision review of 2026-12-03 ([#697](https://github.com/skycao/SYMH_global_Lean/issues/697))
  added 28 entries, in the last section below. None affects a sealed anchor or needs Lean work.
  The authors settled all of them on 2026-12-26 (see "Outcome of #697" below).
- Each new entry says how it was verified. **Checked** means the lead read the cited TeX and
  confirmed the problem. **Reported** means a review agent found it against the TeX and the lead
  read the passage, but nobody re-derived the mathematics.

### Source-revision index (#697)

Issue #697 numbers the passages to revise A1–A17 (printed errors), B1–B19 (statements to
change) and C1–C8 (missing arguments). Each maps to this ledger or to a ruling:

| #697 | Entry | #697 | Entry | #697 | Entry |
|---|---|---|---|---|---|
| A1 | F-§3-measure | B1 | F-§2-kernel-domain | C1 | F-§2-symh-uniqueness, F-§8-rec |
| A2 | F-§3-params | B2 | F-§4-parametrix-zero, F-§4-source-zero | C2 | F-§2-noise-integral |
| A3 | F-§5-threshold, F-§5-vol | B3 | F-§4-polar-origin | C3 | F-§5-linear-propagation |
| A4 | F-§5.3-crude | B4 | F-§5-gauge-ode | C4 | F-§5-picard |
| A5 | F-§8-cite | B5 | F-§10-shifted-comparison | C5 | F-§5 |
| A6 | F-§9-orders | B6 | F-§5-weighted-uniqueness | C6 | F-8c |
| A7 | F-§10-energy-identity | B7 | F-§5-curvature-difference | C7 | F-§11-prep, F-§11-stop, F-§11-measurability |
| A8 | F-§10-rough-jump-power | B8 | F-§6-carriers, F-R, F-7d-2 | C8 | F-§11-off-completion |
| A9 | F-§10-near-YM-error | B9 | F-7d-3 | | |
| A10 | F-§10-gap | B10 | F-§7-uniform-orders | | |
| A11 | F-§10-jensen | B11 | F-§7-linear-evolution, F-78b | | |
| A12 | F-§10-cross-term | B12 | F-78a | | |
| A13 | F-§11-tau2-remark | B13 | F-§10-uh-duality | | |
| A14 | F-§11-slab-constant | B14 | F-§10-curl-fluctuations | | |
| A15 | R-052 | B15 | F-§11-dyadic-smooth | | |
| A16 | F-§11-log | B16 | R-056 | | |
| A17 | F-§5.3-dec | B17 | R-053 | | |
| | | B18 | R-059 (1) | | |
| | | B19 | F-§11-initial-level | | |

### Lean statements and the revised text (2026-12-26)

Two independent review agents compared the frozen statements with `Yang-Mills_Global_revised.tex`,
by reading only. They read the statements touched by the changes and screened about 200 others by
search. The lead checked the main causes below, not every statement.

- **Main theorems.** `global_soft` and `global_hard` express the revised theorems.
- **Norm convention.** `notation:higher-derivatives` and `notation:space-time-derivatives` now
  define the norm of ∇⁽ᵏ⁾ as the square root of the sum of squared norms. Lean keeps the sum of
  norms of the pinned source (R-022 (1), R-024 (1), R-050 (2)). The two agree up to a constant
  factor, and most estimates absorb it. Where a norm meets a fixed threshold, as in
  `covariant_local_wellposedness` or the choice of time steps, the literal statements differ by
  that factor. Sky Cao considers this a small difference of convention, and both the TeX and Lean
  stay as they are.
- **Three other small differences**, none in the main theorems:
  - `largeHiggs_drops_and_deterministicDecrease_le` still assumes ‖h₀‖_{Lʳ} ≥ 1 for the Lᵖ drop,
    which `pr:shiggsdet_decrease` no longer does.
  - The divergence half of `le:curl_square_fluctuations` is not frozen. The curl half is
    `centered_curl_square_fluctuations`.
  - `deterministicIterationCurvatureDerivative` assumes the bound T^{−𝔞} on the rough Higgs part,
    where the revised text allows √(2π)·T^{−𝔞}.

### Outcome of #697 (2026-12-26)

The authors' revised source is `Yang-Mills_Global_revised.tex`. Sky Cao's decision is recorded
[on #697](https://github.com/skycao/SYMH_global_Lean/issues/697#issuecomment-8104651364). This
section supersedes the status **OPEN (source revision)** printed in the individual entries.

| Status | Items |
|---|---|
| `CONFIRMED_ERRATUM`, revised in the TeX (31) | A1–A17; B2, B3, B4, B7, B8, B10, B11, B12, B14, B15, B17, B19; C1, C4 |
| `AUTHOR_RULED`, no change to the TeX (13) | B1, B5, B6, B9, B13, B16, B18; C2, C3, C5, C6, C7, C8 |

The lead compared the revised file with each item. These revised items differ from the suggested
fix or cover only part of it:
- **A7.** The identity is now for F¹²_B, and `notation:higher-derivatives` now defines the ℓ² norm,
  so |∇_B F¹²_B|² = Σᵢ|∇_{B,i}F¹²_B|² as the identity needs. The jump terms at σ are still
  printed; they cancel for smooth B.
- **A12.** F¹²_B is now used, but ∇^k_B e^{…}Ψ_B(σ) is still 𝔤²-valued: read the pairing for each
  component.
- **A15.** Dec⋆ ≤ Dec is now stated. The remark still says that all the quantities are
  𝓕_{t_{m−1}}-measurable (compare R-052). Sky Cao decided to leave this as is.
- **B2.** Source time zero is excluded in the approximate semigroup property and in
  `cor:pB-qB-parametrix`. It is still allowed in `prop:qB-mixed-derivatives-ptwise-bounds` and
  `lemma:qB-mixed-all-derivatives`. Sky Cao decided to leave this as is.
- **B7.** The lemma now states the difference bound, but its use in §11.4 still cites "the proof
  of" the lemma.
- **B8.** Only the integrability of the forcing in the 𝒩 norms is discussed.
- **B11.** The data are now in 𝒞^{−κ}. The kernel at source time 0 and the finiteness of the loss
  factor are unchanged.
- **B14.** The lemma now covers curl and div. The S_det cross terms are still omitted.
- **C1.** Uniqueness for fixed ε is now remarked on. The solution class and the converse of §8.1
  (F-§8-rec) are not spelled out.

B12 is addressed by the new `lem:assumptionB-consequence`, which derives the κ-weighted curvature
bounds from Assumption B.

## F-001 — Time-zero regularity in the modified solution norm

**NOT_AN_ERROR** in the paper. In the pinned source `54eeb35`, Definition
`local:def-modified-solution-space` (L8271–8281) begins “Let $\alpha \in (-1,0)$.”
All the time regularity exponents in its supremum are then negative, so only
the primitive branch of `timeRegLrENorm` is used.

The docstring in `YangMillsGlobal/Frozen/Local/ModSolBlockNorm.lean` (L33–41)
says that the norm is “junk-safe for every α.” Björn reported a failure of
subadditivity at α = 0. At that exponent the supremum also
includes the time-zero value of each derivative word. Smoothness on `Ioc 0 T`
does not control the spatial derivatives of the value at time zero. Two
fields supported at time zero can each fail spatial differentiability at a
point while their sum is smooth and has a nonzero derivative there. The
totalized derivative therefore cannot be used as a linear operation at that
endpoint under the positive-time smoothness hypothesis alone.

Björn Bringmann confirmed that the §§7–8 uses concern the negative exponents
of the modified solution spaces. The frozen declaration stays as approved.
The #105 norm algebra uses the negative-exponent range for source
consumers. [Author confirmation and counterexample](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7091880564)

## F-002 — Internal bound for the propagated jump term

**RESOLVED in Lean** (internal, #100/#98; reviewed 2026-11-27).
- The stronger slab bound, with no (1+𝓕)² factor and with (σ−a)^{1−κ}, is
  `exists_norm_sq_integral_scalarJumpSlice_jumpTerm_le` (`Stochastic/JumpCurlSplit.lean`).
- The C7 rough-jump row `roughJump_jump_row_internal` (`Global/OrdinaryRoughJumpFour.lean`)
  consumes it directly.
- Through that row it feeds the sealed `ordinaryRestartAt`, `modifiedIterationConsumerEstimates` and
  `global_soft`.
- `le:curl_square_expectation` was not frozen, so the printed form is never needed.

The original finding follows. In the pinned source `54eeb35`,
`e:vh_mod_3` (L12616–12626) treats the propagated jump
$e^{(t-\sigma)\Delta_B}J_\sigma$. The printed final bound includes
$(1+\mathcal F_{\sigma,0})^2$ and $\sigma^{1-\kappa}$.

For the translated slab beginning at $a$, Björn Bringmann confirmed the
stronger internal bound with the first factor omitted and the second
replaced by $(\sigma-a)^{1-\kappa}$. Issue #107 will derive the duality step
from the expectation identity and density and use the internal estimate to
derive the approved conclusion. [Author confirmation](https://github.com/skycao/SYMH_global_Lean/issues/107#issuecomment-7091880876)

## F-78a — Curvature weights for class-2κ propagation

**RESOLVED in Lean** (internal; R-043 option (a), R-047; reviewed 2026-11-27).
- A finite loss factor gives a deterministic background of weight 2κ
  (`isDeterministicBackground_roughDataWeight_of_lossFactor_lt_top`,
  `Deterministic/WeightedBackground.lean`).
- §5 existence with estimates is proved for weighted backgrounds
  (`exists_deterministicSystemSol_with_estimates_of_weightedBackground`,
  `Deterministic/WeightedBackgroundExistence.lean`).
- These feed the sealed `deterministic_components_solution_norms_v1` (§8.2) and the §11 chain. No
  frozen §5 statement changed.

The original finding follows. In the pinned source `54eeb35` the footnote at L10669
states, “A slightly weaker version … in which κ is replaced by 2κ, can also be
derived from Assumption B.” The two §7 linear-evolution estimates are used
under that assumption at L9397. The R-037 types use class-`2κ` propagation and
finite loss factor. Proving the doubled curvature weights from finite loss
factor is a separate step toward using frozen propagation uniqueness. Both
doubled weights are now proved: `curvature_weights_of_lossFactor_lt_top`
(`LocalTheory/CurvaturePointwise.lean`) gives the curvature bound and the
weighted covariant divergence bound.
[Source proposal](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7112457141)

**At §8.2 (R-043, option (a)).** The §8.2 call uses the §5 results, whose
background predicate `IsDeterministicBackground S κ` carries the κ curvature
weights. The author kept Assumption B as printed. The §5 results are extended
internally to backgrounds with weight 2κ at a fixed Higgs exponent κ. A
feasibility check found that §5 uses the background curvature bounds only
qualitatively, and that all margins close at background weight 2κ for κ < 1/4.
What remains is to thread the background weight through about ten internal §5
theorems. The old names stay as wrappers, so no frozen file changes.

## F-78b — Finite loss factor in the linear-evolution estimates

**AUTHOR_RULED** under R-037. The §7 standing flow interface does not supply a
finiteness result for the loss factor in the two displays at L8692–8699.
In the extended nonnegative reals a product of infinite loss and a zero
data norm evaluates to zero. The approved types use finite loss, as follows
from Assumption B in the application at L9397.
[Source proposal](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7112457141)

## F-8c — Scale floor in the shorter-horizon trichotomy argument

**RESOLVED in Lean** (#105; reviewed 2026-11-27). The proof proves the shortened hypothesis
for each application; it does not stay on the original horizon.
- `exists_horizon_for_trichotomy_floor` (`LocalTheory/HorizonRestriction.lean`) shortens the horizon
  to T′ = min(T, max(1, 1/(32c))·t), which is comparable to t, and proves the three dyadic floors
  there.
- `Proofs/Section8/TrichotomyTwo.lean` transfers the kernels, the loss bound and the block norms to
  T′.
- This is part of the sealed `trichotomy_two_v1`.

The original finding follows. The step at L10202–10214 reduces the weighted
e2 estimate to the endpoint on a shorter time interval. The floor for
admissible dyadic scales can increase under that restriction, so the
shortened hypothesis must be proved for each application or the proof must
stay on the original horizon.
[Source proposal](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7112457141)

## F-R — Absolute convergence in the Schauder estimates

**APPROVED** in R-038. The `𝒩` norm requires absolute integrability of each
Duhamel integrand. The approved types carry joint L¹ for the forcing where
the right side does not supply it. In the differentiated clauses of displays
2 and 8, S7-29 adds joint L¹ of the original input for both kernel forms.
The conditions suffice for the exchanges of integrals in the proof.
[Convergence discussion](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7108793557) · [Revision 2](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7115491330)

## F-7d-2 — Joint essential supremum and time-slice supremum

**APPROVED** in R-038. The comparisons between displays 1 and 2 and between
7 and 8 at β = 0 and r = ∞ use a representative adjustment. The joint
essential supremum is bounded by the supremum over all indicated time
slices of the spatial essential supremum.
[Source discussion](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7112451242)

## F-7d-3 — Curvature-free mixed-kernel bounds

**RESOLVED in Lean** (internal, R-038; reviewed 2026-11-27).
- `curvatureFreeKernel_mixedBareRows` (`Heat/MixedDerivativeBounds.lean`) gives the mixed rows of
  the curvature-free kernel.
- `schauderBothKernels_localizedRows` (`LocalTheory/SchauderKernelRows.lean`) combines them with the
  curved rows.
- They are consumed by the eight sealed both-kernels Schauder anchors.

The original finding follows. L8402–8404 extends the Schauder
estimates to the Duhamel operator without the curvature term. The mixed
kernel lemma states the derivative estimates for the curvature kernel.
The proof of the curvature-free forms needs the corresponding
`eq:pB-mixed-no-s` and `eq:pB-mixed-with-s` results as internal inputs.
[Source discussion](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7112451242)

## F-§5 — Construction, continuation and uniqueness of the §5 pair

**AUTHOR_RULED** under R-041; all proof obligations (existence and uniqueness) discharged
(2026-11-24). The proof of `prop:Sdet-higgsdet-estimates` (L6920–6991) is an a
priori continuity argument for a pair assumed to exist on [0, T] with smooth data. It leaves two
steps to the reader: the short-time construction on the rough background and its continuation
to the prescribed T ("small adaptations", L6921), and the passage to rough data ("a standard
limiting argument", L6742). The source also proves no uniqueness, although L6706 and L7415 call
the pair "the solution" and L7210 and L7324 apply the proposition on [0, t] to the same pair.
The Lean formalization is to prove the construction inside
`exists_deterministicSystemSol_with_estimates`, and uniqueness in the class of finite continuity
norms N_S(T) and N_h(T; κ) (L6828–6835) as the companion `deterministicSystemSol_eqOn_of_continuityNorm_lt_top` (R-041,
A-026). No hypothesis is added to the source statement. Uniqueness is proved: the companion is
SEALED (2026-11-24). Existence is proved as well, and the existence anchor is SEALED (2026-11-24).
- The short-time construction is in `Deterministic/SystemShortTime{,Regularity,Forcing}.lean`.
- The continuation is in `Deterministic/SystemExistence.lean`.
- No limiting argument over nonlinear solutions is needed for rough data (L6742). The frozen
  premise `IsHiggsDataSplit` provides an Lʳ part and a distribution, and the proof solves directly
  with their covariant heat propagations. The propagation of the rough part is extracted from the
  finite infimum in `covHolderNorm`.

## F-§5-vol — Torus volume in the Lᵖ comparison of the large Higgs norms

**NOTED** (normalization). `Torus2` is `Fin 2 → AddCircle (2π)` with volume 4π², not 1. The
step ‖h₀‖ᵣ^{−2} ≤ ‖h₀‖ₚ^{−2} in L6994–7027 assumes a normalized measure and carries a factor
(4π²)^{1/p−1/r} here. The internal norm-drop lemma
`Proofs.exists_largeHiggs_normDrops_of_lp_trace` absorbs it into its budget Λ. No statement
changes. For the source revision see F-§3-measure and F-§5-threshold (#697 A1, A3).

## F-§8-rec — Existence of the regularized solution and recovery from the fixed point

**RESOLVED INTERNALLY** (2026-11-25, wave 35; omission; no hypothesis is added to the frozen
theorem). Steps (3a) and (3b) below are proved:
- (3a) `Proofs.cutoffMildIdentity_of_localMap_fixedPoint`;
- (3b) `Proofs.isSYMHEpsSol_of_cutoffMildIdentity`.

They take the #106 input facts as premises (the quadratic identity and the linear equations).

**What the source leaves out.**
- **The statement.** `main:thm-covariant-local` (L1795–1814, item (ii) at L1808) refers to "the
  unique solution" of `main:eq-SYMH-eps` for every ε. L1716 names that solution only "provided
  that it exists". The source never proves that it exists on [0, T].
- **What §8 does prove.**
  - §8.1 (L7705–7714, L7770–7928) derives the paracontrolled system from a given solution.
  - `local:prop-main` (L9218–9238) and its proof (L10574–10666) construct and bound fixed points
    of Γ_ε, with uniqueness only inside the ball.
  - L10688–10697, item (f), then identifies these fixed points with the decomposition of
    (A_ε, Φ_ε).
- **The missing converse.** A fixed point of Γ_ε, recombined with S, h, Ψ and the quadratic
  objects, should:
  - solve SYMH-ε classically on (0, T];
  - be smooth through T;
  - have the initial traces (A₀, Φ₀) in 𝒞^{−κ};
  - satisfy the two L∞ bounds of R-028 (7).

  The frozen `IsSYMHLimitOn` asserts this existence. Uniqueness is the frozen
  `isSYMHEpsSol_unique` (R-014).

**How the formalization closes it.** It proves the converse internally, in two steps:
- **(3a)** It recombines the guarded fixed point into the Duhamel identity U − L = (0, v) +
  ∫ 𝔮_B ⊕ 𝔭_B 𝒩(U), with three ingredients:
  - the exact SYMH-ε nonlinearity (`Proofs.cutoffNonlinearity`);
  - the curved kernel 𝔮_B for every connection block;
  - `renormA` and `renormPhi`.

  The curvature-free kernel enters only the estimates (L10288–10345).
- **(3b)** It bootstraps that identity to `IsSYMHEpsSol`.

**Records.** A research probe and an independent audit established the omission and the route
(2026-11-25). It is cross-referenced by the SOURCE_GAP note on `main:thm-covariant-local` in
`DEPGRAPH.md` (L24347).

## F-§5.3-dec — Monotonicity of the decrease term at L14966

**RESOLVED in Lean** (#98; reviewed 2026-11-27). The proof takes the two-endpoint route
recommended below, and monotonicity is never used.
- `rareErrors_decrease_of_envelope` (`Global/ModifiedRareErrors.lean`) bounds the difference of
  the decrease terms using 0 ≤ Dec ≤ X at both endpoints.
- It enters the sealed `modifiedIterationConsumerEstimates` and `global_soft`.
- The source's remark at L14966 stays unproved but is not needed.

The original finding follows. It was noted at the §5.3 freeze (R-051 (3)). In the pinned source
`54eeb35`, the proof
at L14966 states that Dec_t is "nonnegative and increasing in t". Here Dec_t is defined in
`e:dec_defn`, frozen as `deterministicDecrease`. The term γ₁‖h(t)‖₄^{γ₁−4}·(dissipation on (0,t]) is
not obviously monotone, because the terminal L⁴ norm multiplying the dissipation decreases in t.
The frozen §5.3 statement gives `0 ≤ Dec ≤ E₀ − E(B⁺(t), h⁺(t))` at every t (L7284).

This is enough for the use at L14966–14974. The reference energy is nonnegative, so each endpoint
has `0 ≤ Dec ≤ E₀`, which gives |Dec(t₁) − Dec(t₂)| ≤ E₀. Monotonicity is not needed. The #98
formalization should use this two-endpoint bound.

## F-§5.3-crude — Strengthened crude bound used at L14514–14516

**AUTHOR_RULED** under R-051 (2). At m = 0, the modified iteration of #98 (L14514–14516) uses the
bound X₀ − ¼·Dec̃₁ + C τ̃₁^{−7/4}, citing `pr:iteration_detarministic_bounds`. The printed crude
bound `e:iteration_deterministic_bounds_rmk` (L7273–7278) drops the decrease term, so it does not
give that line. The proof calculation at L7315–7319 bounds the correction terms before the
decrease is dropped, so it does give `E ≤ E₀ − ½·Dec + C t^{−7/4}`. The frozen §5.3 statement
carries this form as an excess clause, next to the printed bound.

## F-§11-log — Typo in the near–Yang–Mills endpoint lemma at L14087

**ERRATUM** (typo; found by the #100 audit of `close_YM_connection_internal`). The pinned source
writes log|T^{(L)}| at L14087; the argument needs |log T^{(L)}|. The internal Lean statement uses
`|Real.log T|`.

## F-§11-prep — Measurability of the ordinary preparation

**RESOLVED in Lean** (internal, #100; reviewed 2026-11-27).
- The H7 pieces give a jointly measurable preparation: the measurable smooth flow, the rough slab
  (identified with the first-exit witness by uniqueness), the terminal gauge, the deterministic pair
  and the kernels (`Global/Measurable*.lean`).
- The theorem that consumes them is `selectPreparationForIteration_uniform_internal_thm`
  (`Global/OrdinaryForecastMajorantThree.lean`). It is used in `OrdinaryPacketC4C6`,
  `OrdinaryPacketCheck` and `ModifiedIterationExists`, and so it supplies the sealed
  `ordinaryRestartAt`, `modifiedIterationConsumerEstimates` and `global_soft`.
- The assembled `measurable_deterministic_preparation_internal_thm` and the weaker
  `selectPreparationForIteration_weak_internal_thm` are internal and have no consumer.
- No author decision was needed.

The original finding follows. The ordinary iteration takes the rough background "as in Proposition
`pr:admissible_timescale`" (L13456). That proposition, and the general A-033 version, give the
background, gauge and kernels only existentially. The source does not show that the restart
preparation can be chosen measurably, or predictably, in the incoming state.

The conditional laws of §11.1–11.2 need a jointly measurable preparation. The formalization
constructs one internally as H7. The method: parameterize the landed construction, use countable
choices of slab lengths and bounds, and take measurable Picard limits. Uniqueness then identifies
the limits with the witnesses that carry the estimates. No author decision is needed unless that
identification fails.

## F-§11-stop — Stopping-time property of the ordinary lifetime

**RESOLVED in Lean** (internal, #100; the repaired closure statement is recorded below). The ordinary lifetime τ^{(L)} is called a stopping time (L13452). Its event
uses the local existence event E(T) from the proof of `main:thm-covariant-local`. The source does
not show that E(T) is downward-closed in T, and the enhanced data and cutoff sums are built anew at
each horizon. The tail proof (L13474ff) uses only K⁻¹ ∈ the set.

Planned completion, from a research check of the landed definitions: for a fixed preparation and
noise path, the local event is downward-closed in its horizon.
- At a shorter horizon T′, every removed block has N²T′ ≤ 1/32. Its lag-localized linear and
  Duhamel fields therefore vanish on the shorter slab (early support,
  `LocalTheory/LocalCutoffAnsatzSupport.lean`).
- So the reconstructed enhanced fields agree on [0, T′], and their size and Cauchy distance can
  only decrease under restriction.
- The second clause keeps its fixed reference horizon.

This makes the certificate sections downward-closed. The printed supremum is kept, and
`LifetimeBounds`' rational-section criterion gives the stopping-time property.

Proved in Lean (internal, #100):
- the enhanced-data comparison and downward closure (`Global/OrdinaryCertificate.lean`);
- endpoint attainment, and the closure statement `certifiedAt_mono_and_closed_internal_thm` (`Global/OrdinaryCertificateClosure.lean`).

The reviewed internal closure statement was false as written. The certificate's linear test at horizon T reads the extended background on (t, t + cap] for t ≤ T, so up to 2·cap, but the statement only fixed `Bext = B` on (0, cap]. A counterexample:
- take a flat SO(2) background and a small nonzero path;
- change `Bext` only at the single time 2·cap.

Every shorter certificate is unchanged, but at T = cap the terminal covariant Higgs term becomes arbitrarily large, or no propagation exists. So τ = cap is not attained. The proved version assumes that `Bext` is an initial-class flow on (0, 2·cap]. This is the setting of the source, where the extension is the flow itself, and it is exactly what the measurable preparation (H7) provides. The proved version also assumes cap ≤ 1/128, which the chain supplies. A finite-size bound enters the Cauchy-only alternative; on the explicit-event branch it is automatic.

The adapted measurability of the certificate sections (`hadapted`) is now proved as well
(`exists_measurable_causal_ordinaryCertificate_internal`, `Global/OrdinaryCertificateSizeTwo.lean`).
It gives measurable causal rational sections and a measurable causal lifetime equal a.s. to
`ordinaryLifetime`. Under the project's null-set convention on `𝓕 0`, it also gives the exact
stopping-time property. The stopping-time claim of L13452 is therefore fully formalized
(internal).

## F-§11-slab-constant — A √(2π) factor in the ordinary chain's rough-Higgs L⁴ budget

**AUTHOR_RULED** under R-055 (option A; for #100). Proof-level erratum: §11's use of §5 needs the
doubled exponent a_det = 2a. `le:iteration_basic_bounds` (L13719–13722) asserts
that the hypotheses of `pr:iteration_detarministic_bounds` hold at the ordinary cap
T = T^{(L_m)}. Among them is e:phi_0_smallness_global (L7246–7249),
‖t^{κ/2} e^{tΔ₊}(g₀⁻¹·Φ^rough₀)‖_{L^∞_t L^4_x([0,T])} ≤ T^{−a}. Its proof (L13753–13754) refers
back to admissibility.

Admissibility and the cap give the Hölder-norm bound ≤ L^a ≤ T^{−a}. The L⁴ norm, however,
picks up vol(𝕋²)^{1/4} = √(2π), so the route gives only √(2π)·T^{−a}. This is sharp: constant
data at T = L⁻¹ attain it for every ε and δ₀, as a Lean-verified counterexample shows. The
other three §5 budgets hold with coefficient 1.

Options:
- (A) apply the sealed §5 proposition with exponent 2a, which absorbs the constant on a small
  cap and changes no printed or sealed statement;
- (B) tighten L-admissibility to (2π)^{−1/2} L^a;
- (C) allow the factor at L7248.

In Lean, the selection is proved with this clause weakened to √(2π)·T^{−a}
(`selectPreparationForIteration_weak_internal`). Under R-055 the frozen packet vocabulary
`PreparedSlabBounds` (A-036) carries √(2π)·T^{−a} in its last clause, and the C6 core applies the
sealed §5 provider at a_det = 2a.

## F-§11-dyadic-smooth — Smooth pieces in `le:heat_flow_norm_sol_norm` (L13557–13569)

**AUTHOR_RULED** under R-057 (deviation of the formalization; for #100). The lemma assumes a
decomposition A = Σ_{N ≥ M} A_N without stating the regularity of the pieces; its right-hand side
uses ‖∇_A A_N‖_{L^∞}. The frozen `IsDyadicSum` (A-036) requires every piece to be C^∞. Both
consumers (L13540–13554 and L14443) apply the lemma to the dyadic pieces of `local:prop-main`,
which are smooth, and C4's `RemainderBounds` proves `IsDyadicSum` for them.

## F-§10-rough-jump-power — The rough lag power of `le:curl_square_expectation` (L12590)

**NOTE** (typographic; no gap for the formalization). `le:curl_square_expectation` (L12583ff.,
not frozen) prints the terminal lag exponent −3/8−κ at L12590. In the printed proof, the
undifferentiated bracket at L12642 carries −1/8−κ, and its square does not give that sharper
common factor directly. The downstream uses, C7 at L13993 and the modified scheme at L14862, use
the weaker −3/8−2κ, which is consistent with L12590 since t < 1. The formalization proves C7's
rough-jump input with −3/8−2κ (`roughJumpForecastSquare_internal_thm`,
`Global/OrdinaryRoughJump*.lean`). A freeze of the sharper parent lemma would need its own check.

Source revision (#697 A8; checked). `e:vh_mod_2_2` (−1/8−κ, L12642) and `e:vh_mod_2_3`
(−3/16−κ, L12645) square to −3/8−2κ, while the derivations at L12659 and L12664 give −κ/2. Either
print −κ/2 in `e:vh_mod_2_3` and re-derive `e:vh_mod_2_2` with it, or weaken L12590 to −3/8−2κ,
which is all that L13993 and L14862 use.

## F-§11-initial-level — Rounding the first level of the modified scheme (L14169–14174)

**AUTHOR_RULED** under R-058 (deviation of the formalization; for #98). The modified scheme allows
a real initial level L̃₀ ≥ 1 for the first cap (L14169–14174, L15353–15357), while all frozen
ordinary vocabulary indexes states by natural levels. The formalization starts from ⌈L̃₀⌉, which
is still admissible; the initial moment bounds change by at most the factor 2^{4p}, and no
downstream statement mentions L̃₀.

## F-§10-gap — The time gap in `cor:decrease_expectataion_mono` (L12974)

**AUTHOR_RULED** under R-054 (for #98). The corollary assumes t₀ + T/8 < t_{1/2}. At its only use
(L13079), the times come from `le:exists_YM_close_interval` (L12811–12822), where
t_{1/2} − t₀ = a₀T/|log T|. This is below T/c for every fixed c once T is small. So the
hypothesis fails at the use, and no smaller fixed fraction would help.

The proof (L12986–13025) never uses a lower bound on t_{1/2} − t₀:
- the split needs t₀ < t_{1/2} ≤ T/2;
- the outer terms use (T − t₀)⁻¹ and (T/2)⁻¹;
- the middle term shifts only the noise, so `le:DF_bound`'s t^{-1/2} is taken at t ≥ t₁ > T/8;
- the Gronwall prefactors of the final step carry positive powers of the gap.

The corrected hypothesis is `T/8 ≤ t₀ < t_{1/2} < t_{1/2} + T^{1+κ} ≤ t₁ ≤ 3T/8`. With it, the
corollary covers L13079. The remark at L13006 ("t₀, t_{1/2} ∈ [T/8, 3T/8]") uses only T − t₀ ≳ T
and t_{1/2} ≤ T/2.

## F-§4-parametrix-zero — The source-zero endpoint of `cor:pB-qB-parametrix` (L5161–5182)

**AUTHOR_RULED** under R-060 (an ambiguity; for #108). The corollary allows (s, y), (t, x) with
0 ≤ s < t. Its numerator is
𝒩(B, L, s, t) = L((t−s)/T)^{1−α} s^{−α} (t−s)^α + (‖∂_u B‖_{L¹_u L^∞_x([s,t])} + ‖F‖_{L²_u L^∞_x([s,t])})(t−s)^{1/2}.
The factor s^{−α} is undefined at s = 0 for α > 0.

The factor is read by its right limit:
- for α = 0 it is 1, and the s = 0 estimates are finite, for both curvature orders k = 0, 1;
- for α > 0 and t > 0 the right-hand side at s = 0 is +∞.

The §7 uses are the linear approximation (L10924–10941), the resonance bounds (L11255–11281) and
the three-kernel approximation (L11721–11745). Each applies the corollary inside source-time
integrals, where the slice s = 0 has measure zero, so no consumer changes.

## Source-revision entries (#697, 2026-12-03)

The entries below come from the source-revision review behind #697. It read the 22 entries above,
rulings R-001 to R-062, the 204 `SOURCE_GAP` notes in `DEPGRAPH.md` and the audit reports.
- Each entry was recorded as **OPEN (source revision)** on 2026-12-03 and keeps that wording. Its
  current status is in "Outcome of #697" at the top of this file.
- No entry changes a frozen statement or needs Lean work. Where the formalization meets the
  passage, the entry names how.
- Line numbers are those of the pinned source. The entries follow the order of #697: printed
  errors (A), statements to change (B) and missing arguments (C).

## F-§3-measure — The measure on 𝕋² (L985, L2579–2615)

**OPEN** (source revision, #697 A1; checked). 𝕋² = (ℝ/2πℤ)² (L985), and the periodised heat
kernel (L2579–2615) is written for Lebesgue measure, which has mass 4π². The paper never names the
measure. Three steps treat it as a probability measure:
- F-§5-threshold (L7008);
- F-§10-jensen (L13088);
- F-§11-slab-constant (L13753).

Revision: state |𝕋²| = 4π² in the notation section and fix those three steps. Then re-check the
other Jensen, Hölder and Lᵖ-comparison steps for missing volume factors. In Lean, `Torus2` carries
volume 4π² (F-§5-vol).

## F-§3-params — The order in which the parameters are chosen (L2491–2526)

**OPEN** (source revision, #697 A2; checked). The text chooses ϰ first and 𝔞, γ₀, γ₁, ε₀
"finally". But λ₂ = ϰ ≪ 𝔞 ≪ γ₁−4 ≪ γ₀−2 (L2524) forces γ₀, γ₁ and 𝔞 to be fixed before ϰ.

Revision: list the choices in ≪ order (γ₀, γ₁, 𝔞, then ϰ and its powers, T₀, ε₀, δ_step). Say
that ε₀ is one fixed admissible value ("there exists"), as at L13392–13394. The formalization
follows this order under R-027 (7)–(8) and R-051 (5).

## F-§5-threshold — The threshold of the Higgs drop in `pr:shiggsdet_decrease` (L6763–6775, L7008)

**OPEN** (source revision, #697 A3; checked). The proposition assumes ‖h₀‖_{Lʳ} ≥ 1. Its users,
`e:dec_defn` (L7268–7272) and `le:iteration_deterministic_bounds_mid2`, apply it under
‖h₀‖_{L⁴} ≥ 1. The step T ≤ ‖h₀‖ᵣ⁻² ≤ ‖h₀‖ₚ⁻² at L7008 holds only for a probability measure
(F-§3-measure, F-§5-vol).

Revision: state the drop under ‖h₀‖_{Lᵖ} ≥ 1, or with no threshold (if ‖h₀‖ₚ < 1, then
T ≤ 1 ≤ ‖h₀‖ₚ⁻²), and carry the factor (4π²)^{1/p−1/r}. `e:shiggedet_decrease_L4` needs no
threshold. In Lean the volume factor is absorbed by the internal
`Proofs.exists_largeHiggs_normDrops_of_lp_trace` (F-§5-vol).

## F-§8-cite — A citation outside its hypotheses (L10507–10511, also L9767–9770)

**OPEN** (source revision, #697 A5; checked). The proof cites
`local:lem-sol-different-regularities-weights` (L8318), which assumes η₁ ≥ η₂. Here
η₁ = −1+reg₁−κ < η₂ = −λ. The bound itself holds, because t ≤ T.

Revision: add the case η₁ ≤ η₂, α₁ ≤ α₂ to the lemma, or cite "t ≤ T" as at L9384 and L9435.

## F-§9-orders — Derivative orders in the object bounds (L10780, L10948)

**OPEN** (source revision, #697 A6; reported). Minor.
- `object:lem-linear` takes the 𝒮^{−κ}_N supremum over m ≤ 10 through
  `lemma:object-sobolev-abstract`. That lemma costs three derivatives, so m ≤ 13 is needed.
- `lemma:quadratic-object-non-resonant-bound` claims every m ≥ 0 with the fixed factor 𝔏_T(F)³,
  which controls only ⦀F⦀_{T,100}.

Revision: state m ≤ 13 in `object:lem-linear`, and restrict m in the quadratic lemma to a finite
range.

## F-§10-energy-identity — The identity in `remark:curl_square_expectation_smoothB` (L12462–12468)

**OPEN** (source revision, #697 A7; reported). The energy identity holds only if |∇_B F_B|² means
Σᵢ|∇_{B,i}F|². But `notation:higher-derivatives` (L2540–2545) defines a sum of norms, which can
differ from it by a factor 2. The identity is also printed with a jump at σ, though this lemma has
none.

Revision: use the ℓ² quantity explicitly, and state the identity for the smooth case without a
jump. R-033 records part of this reading.

## F-§10-near-YM-error — The perturbation error in `pr:decay_mechanism_expectation` (L12732–12741)

**OPEN** (source revision, #697 A9; checked). The proof prints the error as
c₀·Gr_T(2C₀F_B)·∫…. But `prop:qB-perturb-near-YM` (L5521) gives
(c₀ + t¹⁰)·exp(C₀t₀‖F_B‖_{L∞}). The printed error drops the t¹⁰ term and replaces the sup-based
exponential by the smaller Gronwall factor.

Revision: print (c₀ + (T−s)¹⁰)·exp(CT‖F_B‖_{L∞}) with a weaker Gaussian rate. The conclusion
survives, because T‖F_B‖_{L∞} ≲ c⋆ log|log T|.

## F-§10-jensen — The Jensen step in `main:prop-YM-connection-decay-mechanism` (L13085–13093)

**OPEN** (source revision, #697 A11; checked). The step
∫_{𝕋²}A²e^{2τA}dy ≥ ‖A‖²_{L¹}e^{2τ‖A‖_{L¹}} needs a probability measure. With dy of mass 4π²
(F-§3-measure) it fails for constant A.

Revision: write ≥ (4π²)⁻¹‖A‖²_{L¹}·exp(2τ‖A‖_{L¹}/4π²) and set c := a₀C₂/(4π²c_𝔤). The bound
≳ |log T|^{1+2c}/T survives with the smaller c. The internal Lean step
`nearYMWholeSlab_jensen_sq_exp` (`Stochastic/NearYMWholeSlabScalar.lean`) uses the actual volume.

## F-§10-cross-term — The pairing in `le:cross_term_expansion` (L13136–13143)

**OPEN** (source revision, #697 A12; checked). ⟨F_B(t,x), (∇^k_B e^{…}Ψ_B(σ))(x)⟩_𝔤 pairs a
two-form with a 𝔤²-valued one-form. The uses (L13973–13974, L15196) need ⟨F¹²_B, curl_B Z⟩.

Revision: state the lemma for ⟨F¹²_B, (∇^k_B Z)^j⟩ for all k, j ∈ {1, 2}, or directly for the
curl. R-033 records only the reading.

## F-§11-tau2-remark — The sign remark in `rmk:tau_lower_bound` (L13289–13291)

**OPEN** (source revision, #697 A13; checked). Cosmetic. The remark says the bound "turns negative
at t = 1", but ε₀t⁻¹log t⁻¹ vanishes at t = 1.

Revision: "vanishes at t = 1 (so T⁽²⁾(A) ≤ 1)".

## F-§2-kernel-domain — The domain of the kernels in `kernel:def-kernels` (L1440, L1453–1465)

**OPEN** (source revision, #697 B1; reported). The kernels are defined for "a smooth solution
B : [0,T]×𝕋^d". But ξ_{B,ε} and ζ_{B,ε} (L1692–1697), §7 and §10 use 𝔭_B and 𝔮_B for B in ℐ_T,
which is only 𝒞^{−κ} at t = 0.

Revision: define the kernels for 0 < s < t ≤ T and a flow smooth on (0,T]; they depend only on B
on [s,t]. The slice s = 0 is a null set in L1696–1697. The formalization follows this reading
under R-021 (5).

## F-§4-source-zero — Source time zero in the kernel estimates (L4734–4743, L5063–5074, L8441–8459)

**OPEN** (source revision, #697 B2; reported). These estimates allow source time zero (s₀ = 0,
r₀ = 0, s = 0). There a factor s^{−α}, r₀^{−α/2} or min(s, ·)^{−m/2} is undefined. L8441 also
needs 𝔮_B at s = 0 with rough B(0). The case of `cor:pB-qB-parametrix` (L5161–5182) is
F-§4-parametrix-zero (R-060).

Revision: restrict to positive source time, or state once in the notation section that
0^{−a} = +∞, so the estimate is vacuous at s = 0. Every consumer integrates over s, where s = 0 is
a null set. See also R-045 D4.

## F-§4-polar-origin — The origin in the plane-polar lemmas (L5768–5776, L5795–5809)

**OPEN** (source revision, #697 B3; reported). The two lemmas allow |x| ≤ 1/10, which includes
x = 0, where the polar frame e_r, e_θ (L5346) is undefined.

Revision: state the polar estimates for 0 < |x| ≤ 1/10; the Cartesian outputs extend by
continuity.

## F-§5-gauge-ode — The gauge of `pr:admissible_timescale_general` (L6286–6312, L6343–6365)

**OPEN** (source revision, #697 B4; reported). `le:B-YMHFsmooth-heat-comparison` takes g "as in
the statement of the proposition", but the proposition does not determine g: on a flat
background, any spatially constant g(t) with g(0) = 1 qualifies. The proof (L6640–6648) uses the
gauge ODE with g(T) = 1 from L6388–6409.

Revision: add the gauge ODE and its terminal condition to the proposition's conclusions, or refer
to "the g constructed in the proof". R-036 records only the reading.

## F-§10-shifted-comparison — A shifted start time in `le:lollipop_difference` (L13119)

**OPEN** (source revision, #697 B5; checked). The proof applies
`le:B-YMHFsmooth-heat-comparison` "with the equations shifted to start at time s", but that lemma
is stated only from time 0.

Revision: state the lemma for any start time s ∈ [0,T), with the same (B, B̄, g) and constants.
Its proof (L6688–6697) carries over.

## F-§5-weighted-uniqueness — The uniqueness class in `le:perturbed_YMHF-general` (L6370)

**OPEN** (source revision, #697 B6; reported). Minor. The lemma claims a unique
B♯ ∈ C⁰_t𝒞^{−κ}. The proof closes only in the weighted norm max_{j≤2}‖t^{(j+κ)/2}∇ʲb‖_∞, and
uniqueness in the plain class is exactly what L6321–6338 leaves open (F-§5-linear-propagation).

Revision: say "unique in the weighted class", or "a".

## F-§5-curvature-difference — The difference bound of `le:pertrubted_YMHF_curvature` (L6515–6528)

**OPEN** (source revision, #697 B7; checked). The lemma gives a one-sided comparison of norms.
L14820–14823 and L15275–15277 cite "the proof of" it for the difference bound
‖F¹²_{B⋆} − Ad_{g̃⋆}F¹²_{B⁺⋆}‖_∞ ≲ τ⋆^{−1/2−κ/2−2𝔞}.

Revision: state the difference bound, in both gauges, as part of the lemma, and cite it there.

## F-§6-carriers — Meaning of the carriers in §§6–7 (L7945–7954, L8146–8152, L8184, L8344–8356)

**OPEN** (source revision, #697 B8; ledger). The pieces are recorded in F-R, F-7d-2, R-032, R-038,
R-039, R-046 and R-049. This entry asks for one convention paragraph in the source.
- The paraproducts are infinite dyadic sums with no stated convergence.
- The remainder rows are written as full-function products, which are undefined on parts of the
  fixed-point ball.
- ‖φ‖_𝒩 is defined for any φ, though the Duhamel integrand must be absolutely integrable.
- At β = 0, r = ∞, the joint essential supremum and the supremum of time slices are conflated.

Revision, as one paragraph:
- products are read blockwise after Duhamel (Σ 𝒟_K Q(U_M, V_N)), and converge absolutely when the
  right side is finite;
- 𝒩 is defined for φ smooth on (0,T]×𝕋² with ∬|𝔮||φ| < ∞, and is +∞ otherwise;
- the Schauder estimates assume joint L¹ of the forcing.

## F-§7-uniform-orders — Uniformity over 𝒫 in `lemma:qB-mixed-all-derivatives` (L8440–8460)

**OPEN** (source revision, #697 B10; reported). The lemma is stated "for all k, m ≥ 0", including
the mollified kernel. The class 𝒫 (L1679–1685) bounds ρ⁽ᵏ⁾ only for k ≤ 20, so the constants are
uniform over 𝒫 only up to a bounded order. Yet L1796 fixes C₀ and c₀ before ρ.

Revision: say the constants are uniform over 𝒫 for k, m ≤ 10, which is all that §§7–9 use. The
formalization follows R-032 (12).

## F-§7-linear-evolution — Data and source time in `local:lem-linear-evolution-sol` (L8691–8735)

**OPEN** (source revision, #697 B11; checked). Extends F-78b.
- The hypothesis is "φ₀ : 𝕋² → V", but (2) is applied to the distributional rough part
  (L9396–9400).
- ∫𝔭_{B,N}(0,y;t,x)φ₀(y)dy uses the kernel at source time 0, where B(0) ∈ 𝒞^{−κ}.
- The loss factor must be finite, since ∞·0 = 0 (F-78b).

Revision:
- define the block as χ_N(t)·v, where v is the covariant heat propagation of φ₀ (class 2κ under
  Assumption B);
- state (2) for distributions, and assume Λ_T(F) < ∞;
- prove (1) at positive times via the semigroup and the domination |e^{tΔ_B}h| ≤ e^{tΔ}|h|.

The formalization follows R-037 and R-044.

## F-§10-uh-duality — The duality step of `le:uh_bound` (L12481–12553)

**OPEN** (source revision, #697 B13; reported). The duality ranges over every h ∈ L², but the
derivative estimates differentiate ‖K^{1/2}u_h‖² in time, which needs a strong solution.
L12492–12495 applies the homogeneous `lemma:curl-equation` (L3102–3120) to the forced equation.

Revision: state the estimates for smooth h and pass to L² by density. Add the forced curl
equation, and define u_h by Duhamel. R-033 records part of this reading.

## F-§10-curl-fluctuations — The direction in `le:curl_square_fluctuations` (L13224–13233)

**OPEN** (source revision, #697 B14; checked). The lemma bounds the Wick-ordered ‖∇^k Z‖² for one
direction k. Its uses (L15117, L15188, L15288) need the Wick-ordered ‖curl_B Z‖², and the lemma
does not control its cross term −2⟨∇¹Z², ∇²Z¹⟩. L15293 also omits the S_det cross terms.

Revision: state the lemma for curl and div, or for any first-order combination of the ∇^k Z^j (the
proof is the same), and write out the cross terms. R-033 records the companion statement.

## F-§2-symh-uniqueness — Solution class and uniqueness for SYMH-ε (L1716–1720, L1808)

**OPEN** (source revision, #697 C1; checked). "The unique solution … provided that it exists"
names no solution class, and no uniqueness is proved: §8 gives uniqueness only inside the
fixed-point ball. Existence on [0,T] is F-§8-rec.

Revision, to add:
1. The solution class: C^∞ on (0,T]×𝕋², C⁰_t𝒞^{−κ} with trace (A₀, Φ₀),
   sup t^{κ/2}‖Φ_ε‖_∞ < ∞ and sup ‖A_ε − B‖_∞ < ∞.
2. Uniqueness in that class.
3. The converse of §8.1 (F-§8-rec).

In Lean the class is the frozen `IsSYMHEpsSol` (R-014, R-028 (7)). Uniqueness is the sealed
`isSYMHEpsSol_unique`, proved by duality with the reversed adjoint equation
(`audits/2026-11-22-seal-symh-eps-uniqueness.md`).

## F-§2-noise-integral — The stochastic integrals ξ_{B,ε}, ζ_{B,ε} and Ψ_B (L1692–1701, L1855–1859)

**OPEN** (source revision, #697 C2; reported). The paper never says which stochastic integral
ξ_{B,ε} and ζ_{B,ε} are. It also never shows:
- how they converge at s = 0, where B is rough and the kernel derivatives blow up;
- that they have a version jointly smooth on (0,T]×𝕋²;
- that the limits Ψ_B equal the Wiener integrals whose moments it computes by Itô isometry
  (L10846–10850, L11643–11647, L12481–12486, L14153–14155).

Revision, to add:
- a definition: either a Wiener integral for a background independent of the noise, or the
  pathwise limit as r ↓ 0 of ∫_r^t by integration by parts (the formalization's choice, R-021 (6),
  R-028 (2)–(3));
- a statement that a smooth version exists;
- a lemma identifying the a.s. limits with the Wiener integrals on a common event.

## F-§5-linear-propagation — Well-posedness behind `notation:linear-propagation` (L6229–6245, L6321–6338)

**OPEN** (source revision, #697 C3; checked). The notation assumes a unique YM flow from
A ∈ 𝒞^{−κ}, which L6321–6338 leaves open. It also assumes a unique solution u in an unnamed
class; well-posedness is "standard parabolic theory" (L6243). ℐ_T, the covariant Hölder norms and
‖·‖_{cov,−κ} all depend on it.

Revision:
- define the propagators relative to a given flow B;
- name the class: C⁰_t𝒞^{−κ}, smooth for t > 0, with weighted bounds and u(t) → u₀ in 𝒞^{−κ};
- prove existence, uniqueness and the semigroup property;
- revisit the remark at L6338 that flow uniqueness "will not actually be needed". The
  formalization uses it to identify the measurable constructions with the witnesses that carry
  the estimates.

The formalization follows R-021 (1)–(4) and R-022 (7), (9).

## F-§5-picard — The Picard step in the proof of `lemma:ymgf-low-regularity-uniqueness` (L6611–6613)

**OPEN** (source revision, #697 C4; checked). Wenhao Zhao raised this on #44. The proof solves for
the gauge h ∈ C⁰_t𝒞^{2−2κ} "by a standard Picard iteration argument". The only stated input is
‖t^κ ∂^ℓB_ℓ‖_{L^∞_{t,x}} < ∞, so the forcing Ad_h(∂^ℓB_ℓ) is O(s^{−κ}). The heat flow costs
(t−s)^{−1+κ} from L^∞ to 𝒞^{2−2κ}, and the time integral ∫₀ᵗ(t−s)^{−1+κ}s^{−κ}ds equals the
Beta value Beta(κ, 1−κ), which does not depend on t. The step is therefore critical:
- the Duhamel term is bounded in 𝒞^{2−2κ} but does not tend to 0, so continuity of h at t = 0 in
  𝒞^{2−2κ} does not follow;
- the Lipschitz constant of h ↦ Ad_h(∂^ℓB_ℓ) does not shrink with T₁.

Uniqueness, the lemma's conclusion, survives, since a C¹ gauge suffices. This is the route of
#44, which proved only the uniqueness.

Revision: claim h ∈ L^∞_t𝒞^{2−2κ} ∩ C⁰_tC¹, or run the iteration in a subcritical space.

The lead redid this scaling count on 2026-12-03. It is the independent check that `HANDOFF.md`
asked for before recording the observation.

## F-§11-measurability — Measurability, stopping times and pasting in §11

**OPEN** (source revision, #697 C7; checked). This entry covers L13451–13460, L13634–13678,
L14189–14258, L15306–15341, L15367–15369 and L15610 (see also L1928–1954). The ordinary-scheme
parts are F-§11-prep and F-§11-stop; this entry adds the rest. The paper asserts the following
but does not prove them.
- (a) A measurable choice of the restart preparation (gauge, rough flow, S, h, kernels, linear
  fields) as functions of the incoming state. L13656 claims it, but these objects come
  existentially from `pr:admissible_timescale` (F-§11-prep).
- (b) That τ^{(L)} is a stopping time and its supremum is attained. E(T) and the tests must be
  downward closed in T, although the enhanced data are rebuilt at each horizon. The scheme also
  uses the bounds at T = τ^{(L)} itself (F-§11-stop).
- (c) The strong Markov restart at a random index (L15610). The paper itself calls the Markov
  property "not a priori obvious" (L15649–15651).
- (d) Measurability of the observables whose moments are taken. ‖·‖_{cov,−κ} is an infimum over
  gauge and flow witnesses.
- (e) The construction of the global process: pasting (L15367–15369), identification of the right
  limits with the next data, null-set repair and adaptedness.

Revision: one subsection, "Measurability of the iteration scheme". The formalization's route:
- parameterize the construction, use countable choices of slab lengths and bounds and measurable
  Picard limits, and identify the result with the estimated witnesses by uniqueness;
- removed dyadic blocks have N²T′ ≤ 1/32 and vanish on a shorter slab, so the certificates are
  downward closed;
- closure needs the extended background to be an initial-class flow on (0, 2·cap], and the
  filtration to be complete and right-continuous (R-018, R-029).

## F-§11-off-completion — Moments off the completion event in §11.4 (L14810–14818, L15025–15029, L15079–15093, L15142–15161)

**OPEN** (source revision, #697 C8; reported). In the modified scheme, moments off the completion
event are taken from bounds that hold only on it.
- L15025 takes 𝔼[𝓔(Ã^{+,⋆})^p | …] ≲ (τ̃⋆)^{−10p} from a lemma that assumes completion.
- L15161 omits the third term.
- L15079–15093 ("essentially the same as `pr:expectation_one_step`") applies §10 to a forecast
  background that contains the unrestricted midpoint transfer. It uses an indicator 1_{𝓔_m} that
  depends on later noise (compare R-052).

Revision:
- add an unrestricted conditional moment bound for the midpoint transfer (Gaussian, via
  `le:lollipop_negative_holder`);
- combine it with the crude deterministic bound and Cauchy–Schwarz against the rare-event bounds;
- for the forecast estimates, use an ℋ_m-measurable cutoff G_m ⊇ 𝓔_m.
