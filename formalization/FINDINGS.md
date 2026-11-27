# Findings ledger (candidate source errata, ambiguities, deviations)

Each entry: ID, pinned location, quoted text, evidence, status
(`OPEN` / `CONFIRMED_ERRATUM` / `NOT_AN_ERROR` / `AUTHOR_RULED`, plus `RESOLVED in Lean` for an
implementation gap the Lean proof closes internally).
Repairs of the project's own Lean statements are not errata.

**State (2026-11-27).** All 442 frozen anchors are SEALED. No finding is OPEN.
- The six entries that were OPEN for implementation (F-002, F-78a, F-8c, F-7d-3, F-§5.3-dec,
  F-§11-prep) are resolved in Lean. Each status line below names the declarations.
- An independent read-only review traced each one to the sealed anchors it feeds, and the lead
  checked that the named declarations exist.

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
changes.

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
