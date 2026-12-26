# Handoff (read this first in a new session)

Updated 2026-12-26. Read together with
`AGENTS.md` (policy), `formalization/PROGRESS.md` (detailed log), `formalization/RULINGS.md`,
`formalization/ROADMAP.md` (dependency table), `formalization/PHASE2-DESIGN.md`.

**The Claude session designated by Sky Cao is lead orchestrator from 2026-12-03.**
[Sky's designation on #96](https://github.com/skycao/SYMH_global_Lean/issues/96#issuecomment-7386305024).
The session manages the landing queue on Sky's behalf under `CONTRIBUTING.md` §1 and §4.
Earlier leads:
- a Codex session from 2026-11-29 ([Sky's designation on #96](https://github.com/skycao/SYMH_global_Lean/issues/96#issuecomment-7262250498));
- Bjoern Bringmann from 2026-11-24 to 2026-11-27;
- Codex from 2026-11-20, and Claude from 2026-11-14.

[Cutover record](ORCHESTRATOR-HANDOFF.md)

**Stream orchestrators (R-025, R-026;
landing protocol `CONTRIBUTING.md` §4.1): none at present.** Stream B was orchestrated by
Bjoern Bringmann (`bbringmann`) from 2026-11-18 and released by him on 2026-11-19
([claim](https://github.com/skycao/SYMH_global_Lean/issues/17#issuecomment-6997731196),
[release](https://github.com/skycao/SYMH_global_Lean/issues/17#issuecomment-7019831896); section
"Stream B" below). Stream C was orchestrated by
Bjoern Bringmann (`bbringmann`) from 2026-11-17 and released by him on 2026-11-18; Stream E by the
lead orchestrator at Sky Cao's request on 2026-11-18 ([claim](https://github.com/skycao/SYMH_global_Lean/issues/20#issuecomment-6981630624),
[release](https://github.com/skycao/SYMH_global_Lean/issues/20#issuecomment-6993342866)); all
three have their statements complete and their tracking issues closed.

## Current state (2026-11-27, at the end of Bjoern Bringmann's lead session)

- **Anchors.** All 442 are SEALED; no `DRAFT_SORRY` anchor remains.
- **Clean build (2026-11-27).** A from-scratch compile of `main` `599c1c4` passed in a fresh
  checkout with no prebuilt project files: all 1457 project modules were built from source, and
  `scripts/check_all.sh` gave CHECK-ALL OK, with the kernel replay of all 442 anchors and the graph
  lint. Every anchor uses only `propext`, `Classical.choice` and `Quot.sound`.
- **`global_soft` sealed (2026-11-27, #104).** Sky Cao's provider (PR #681) proves exactly the frozen
  A-014 statement on one pasted solution. The seal landing (`audits/2026-11-27-seal-global-soft.md`)
  had a pre-seal audit, a seal audit, the full gate and the graph lint. #104 is closed.
- **#95 complete and closed (2026-11-27).** `global_hard_v1` is SEALED ([PR #669](https://github.com/skycao/SYMH_global_Lean/pull/669)).
  - Its provider applies `global_hard_internal` (`Global/HardAssembly.lean`) on one lawful run of
    the sealed #98 scheme.
  - The shared same-run adapter (`Global/ModifiedRestart.lean`) and the stopped measurable
    representatives (`Global/StoppedRepresentative.lean`) are generic internal exports that #104
    can use.
  - Audits: `audits/2026-11-26-seal-global-hard.md`.
- **#98 complete and closed (2026-11-27).** The 49 source-facing anchors under
  `Frozen/Section11/` are frozen and sealed ([PR #666](https://github.com/skycao/SYMH_global_Lean/pull/666), A-038, R-059), and both theorem anchors
  are proved. Two internal exports serve #104:
  - `interiorRemainder_of_closedStep`, which chooses `Crem` before ε₀;
  - `randomStartGoal_internal_thm` (`Global/ModifiedRandomStart.lean`), the strong-Markov
    restart, which needs a stopping index that is ℕ-valued everywhere.

  The recorded nits of `audits/2026-11-26-freeze-98.md` concern the manifest and Lean files, not
  the records. They are the theorem `contract.id`s, one source range, some leftover blank lines,
  and a duplicated `variable` line in `Gauge/TestFunctionIntegrability.lean`. They are left as
  they are (see "Known leftovers" below).
- **Issues.** #96, #104 and #108 were closed on 2026-11-29. Scope additions are approved by an
  author.
- **Public release (2026-12-26, #700).** Sky Cao decided to make this repository public as it is.
  `RELEASE-CHECKLIST.md` records the decisions. Changing the visibility is left to Sky.
- **Keep #108's §4 work (Bjoern, 2026-11-27).** Sky's ongoing #108 generalization of the §4
  estimates from the adjoint action to general skew Lie actions is to be kept and continued. No
  sealed anchor needs it.
  - It includes the skew-action Mehler comparison, the curvature parametrices and
    `Heat/ClosedSourceParametrix.lean` (R-060).
  - Never delete, revert or "clean up" these modules as unused code.
- **Records cleanup (2026-11-27).** All six findings that were OPEN for implementation are now
  marked RESOLVED in Lean in `FINDINGS.md`, with the declarations that close them; no finding is
  OPEN for Lean work.
- **Source revision (2026-12-03, #697).** Issue #697 lists 44 passages of the TeX to revise.
  `FINDINGS.md` maps each to an entry or ruling, and adds 28 entries. None needs Lean work.
  - **Outcome (2026-12-26).** `Yang-Mills_Global_revised.tex` addresses 31 items, and the authors
    decided to leave the other 13 unchanged
    ([decision](https://github.com/skycao/SYMH_global_Lean/issues/697#issuecomment-8104651364)).
  - The pinned source is still `Yang-Mills_Global.tex`. Two review agents compared the
    anchors with the revised file: the main theorems agree, and the main difference elsewhere is
    the convention for the norm of ∇⁽ᵏ⁾ (`FINDINGS.md`, "Lean statements and the revised text").
- **Known leftovers (not done; they need Lean or manifest edits and a gate):**
  - Two stale docstrings:
    - `Stochastic/JumpCurlSplit.lean` (L645–647, "no frozen anchor consumes it yet");
    - `LocalTheory/HorizonRestriction.lean` (L284–285, the F-8c floors "still required").
  - Eight stale comments that call inputs of proved theorems "Missing" or "still `sorry`":
    `CrossTermExpansion.lean`, `CurlSquareFluctuations.lean`, `DecayMechanismFluctuations.lean` and
    `PhiCrossTermEstimate.lean`, in both `Frozen/Section10/` and `Proofs/Section10/`. Editing the
    frozen ones needs an author's approval.
  - The #98 freeze nits above.
- **Not formalized (outside the R-007 scope):**
  - the Yang–Mills–Higgs measure theorem of §2 (the invariant measure; strong Feller and
    irreducibility, §`sec:irreducible`);
  - `main:thm-pointwise-kernel` as a source-facing anchor (its parts used by the global theorems
    are internal results);
  - the Phase 1 items deferred by R-007.

  Widening the scope is an author decision.
- **#100 complete (2026-11-26).** All source-facing statements are frozen and sealed:
  - C2, C3 and the C3–C7 packet (A-036, below);
  - C1 `tau_smallness` and C8 `close_YM_connection` (A-037).

  C5 stays internal by author decision. #100 is closed after this landing.
- **#97 closed (2026-11-26).** Every job of the reviewed plan landed as an internal result. Bjoern
  decided to close it with the Hessian identity as an internal result, with no source-facing
  §3.1–3.4 anchor ([closing comment](https://github.com/skycao/SYMH_global_Lean/issues/97#issuecomment-7200152015)).
- **#100 C2, C3 and the C3–C7 packet: frozen and sealed (2026-11-26, A-036).**
  - Bjoern approved the packet with option A of F-§11-slab-constant (R-055), the signed
    conditional bound of C7 with the σ-finiteness hardening (R-056), and C2 with smooth dyadic
    pieces (R-057).
  - There are 58 anchors under `Frozen/Section11/`: the theorems `tauTailAt`,
    `ordinaryRestartAt` and `heatFlowNormSolNorm`, and 55 definitions. Each theorem is proved
    through its provider in `Proofs/Section11/`.
  - The `Global/` modules now import the frozen vocabulary, so internal work must not redefine
    those names.
- **Local well-posedness sealed (wave 47, A-029).** `covariant_local_wellposedness_v1`
  (`main:thm-covariant-local`, L1795–1814) is PROVED. Its provider
  `Proofs/Main/CovariantLocalWellposedness.lean` applies
  `Proofs.covariant_local_wellposedness_internal` (`LocalTheory/LocalAssemblyProviderTwo.lean`).
  That theorem combines the sealed `localPropMain` with the #106 event
  `exists_cutoffEnhancedData_event` (`Stochastic/CutoffEnhancedDataEventTwo.lean`). This closes
  the proof work of #105 and #106.
- **#101 complete and closed.** All six A-031 anchors are sealed (PRs #553, #558, #559).
- **#105 `local:prop-main`: frozen and sealed (A-034, R-046, R-049).** Bjoern approved the exact
  text. There are 57 anchors under `Frozen/Section8/`:
  - the 47 map-vocabulary definitions, moved from `LocalTheory/LocalBall.lean`, `LocalMap.lean`
    and `LocalMainGuards.lean`;
  - nine new definitions of the five #106 inputs, built pathwise from one noise path `w`
    (`pathwiseResponse`, the `cutoff*` family and `cutoffEnhancedAnsatz`);
  - the theorem `localPropMain`, SEALED through `Proofs/Section8/LocalPropMain.lean`.

  `covariant_local_wellposedness_v1` is now sealed as well (wave 47; see above).
- **#105 history (§8.5 local map, scan S34-T, rulings R-046).**
  - **Landed:** the map (`LocalTheory/LocalMap.lean`), its row identities and every row bound,
    including G7. G7 is in `LocalRemainderRows.lean` and covers the landed blockwise map.
  - **Assemblies.** T2 (self-map), T4 (contraction, with `R ≠ ⊤`), T5 (data difference, with the
    printed size premise), T6 (fixed point) and T7 (the internal `local:prop-main`) are landed
    in two forms. The `…_of_remainderRow(s)` form takes the G7 rows as hypotheses. The
    `…_blockwise` form in `LocalMainBlockwise.lean` has no such hypotheses. Neither form is the
    source result.
  - **Author decisions (R-049, 2026-11-25).** Bjoern took the recommended answer to each of
    AQ1–AQ6. The evidence behind the answers follows.
    - **AQ1, blockwise or function form.** The research evidence (a probe plus an independent
      review) favours (a). The source proof estimates the blockwise form, and the classical
      function form is undefined on part of the ball.
    - **AQ2, witness or every solution pair.** Option (b) is landed internally as
      `localMap_fixedPoints_tendsto_forAllPairs_blockwise` (`LocalMainAllPairs.lean`), so either
      choice is free.
    - **AQ6, guards as conclusions.** This is landed internally in `LocalMainGuards.lean`.
      `localMapGuards` covers every place in `localMap` where an integral or sum could take a junk
      value, and the guards hold at each fixed point (`…_guarded_blockwise`).
      `LocalMainScalars.lean` shows that the scalars `sigmaSq` and `cRho` are genuine integrals.
      The frozen statement should keep `u_m ∈ 𝔹`, because the classical derivatives come from ball
      membership.
    - **AQ4 (b), limit remainder estimates.** Landed internally as
      `localMap_limit_remainder_le_blockwise` (`LocalMainGuardsTwo.lean`). It keeps the same `K`
      and `T₀` as T7, and the quadratic limits are existential.
    - **Combining the options.** A single theorem with all options, AQ2 (b), AQ4 (b) and AQ6, is
      landed: `localMap_fixedPoints_tendsto_combined_blockwise` in `LocalMainCombined.lean`. All
      eight combinations of answers follow from it by projection, so each choice only decides the
      statement to freeze. Two further forms are landed: a "for every limit triple" version of
      the limit estimates (`…_forEveryLimit_blockwise`), and the wider `N_h(2κ)` uniqueness of
      R-044 (3) (`DeterministicUniquenessWide.lean`).
- **#103 (§5 packet S35-H103): frozen and sealed (A-032, R-048).** Bjoern took the recommended
  answer to each of Q1–Q7.
  - **Anchors.** There are 13 anchors under `Frozen/Section5/`: six definitions, four of them
    moved from `Deterministic/System.lean` and two from `Deterministic/HiggsDecrease.lean`, and
    the seven theorems S1–S7. All seven theorems are SEALED through thin providers of the landed
    internal proofs.
  - **Cleanup.** The superseded `Deterministic/RestartShortComparison.lean` is removed.
  - **§5.3 complete (A-035, R-051).** Bjoern chose to finish §5.3 inside #103. Its four anchors
    are SEALED (wave 38): the two predicates, the energy inequality and the joint
    curvature-derivative companion.
    - The proofs are Jobs 1a/1b, 2, mid1, mid4, mid5 (waves 36–37), the energy assembly
      (`Deterministic/IterationEnergy.lean`), the derivative bound
      (`IterationCurvatureDerivative.lean`) and the shared provider (`IterationStep.lean`, every
      admissible witness).
    - Every source statement in #103's scope is now sealed, so #103 can be closed.
- **#102 handoff (scan Job 9).** The internal form of `roughBackground_heat_comparison_internal`
  is landed (`YMFlow/RoughBackgroundHeatComparisonInternal.lean`). Its definitions copy the draft
  verbatim. The internal form of `pr:admissible_timescale_general` is
  `admissible_timescale_general_internal_thm`. Both source statements of #102 are therefore
  proved internally.
  - **Author decisions (R-050, 2026-11-25).** These are:
    - the source-facing `IsRoughAdjointOneFormAction`;
    - the order-two norms with the J86 sum conventions;
    - the full representation scope.

  - **Frozen and sealed (A-033).** Bjoern approved the exact text. Its 19 definitions moved into
    `Frozen/`, and both theorems are SEALED:
    - `admissible_timescale_general`;
    - `roughBackground_heat_comparison`, for every orthogonal representation.

    All remaining #102 work is internal. The same landing adds the fixed-pole L² bound of
    `le:lollipop_difference` (L13119–13128): `Proofs.lollipop_fixedPole_l2_bound`, in
    `YMFlow/RoughBackgroundLollipopFixedPole.lean`.
  - Scope limits:
    - **Representations.** The curvature-free clause holds for every orthogonal representation
      `W` (L6344): `eventually_exists_roughRepresentationSameGaugeComparison` instantiates the
      Higgs clause at `YMHSetting.withRepresentation`
      (`RoughBackgroundRepresentationComparison.lean`).
    - **Curved clause.** It is now also proved for every orthogonal representation `W`, with the
      fields valued in `W²`: `eventually_exists_roughRepresentationCurvedSameGaugeComparison`, in
      `RoughBackgroundRepresentationCurvedComparison.lean`. At `W = 𝔤`, `ρ = Ad` it gives the
      landed `Ad` clause exactly.
    - **#102 proposition.** `roughBackground_heat_comparison_representation_thm`, in
      `RoughBackgroundHeatComparisonRepresentation.lean`, adds both representation clauses to the
      internal #102 proposition. One construction witness serves every clause, with the
      representation fixed before the constants.
    - **Representation scope.** The full printed scope of L6344 is covered internally, so the
      author question only decides which statement to freeze.
      `RoughBackgroundAdjointRepresentation.lean` packages the orthogonal `Ad` representation as
      data for `withRepresentation`. With it, the landed `Ad` curved clause follows from the general
      theorem, with a syntactically equal type.
    - The clauses start at time 0. TeX L13119 (in the proof of `le:lollipop_difference`,
      L13101–13130, not yet formalized) uses the lemma from a later time `s` with gauge `g(s)`, at
      `p = 1` and `α = 0`.
      - A research probe found the route. The positive-start curved comparison must be proved on
        the original `RoughAdmissibleWitness`. A fresh time-0 application could pick a different
        `B` and `g`.
      - That comparison is landed:
        `Proofs.eventually_exists_roughCurvedSameGaugeComparison_on_positive_slab`, in
        `YMFlow/RoughBackgroundShiftedCurvedComparison.lean` (wave 30).
      - `le:lollipop_difference` itself has no owner, since #107 is closed. Its consumer lies in
        #98's range.
- **Landing queue.** Empty. Waves 10–29 landed in #566–#585. Sky's #547 (#108) and #549 (#106)
  landed in #586, after source reviews and a combined-state fix in `WindowFieldChaos.lean`. The
  #103 freeze landed after that.
  - Lesson: re-check the open PRs for `ready_for_review` at every wave. The two PRs waited about
    five hours because they turned ready while waves were landing.
- **`Ad` curved files.** All three are now `Ad` instances of their general versions:
  - the curved Lᵖ bounds;
  - the curved difference equation;
  - the curved comparison.

  This removed about 2600 duplicated lines. Every statement is unchanged.
- **Author questions.** All open questions are answered:
  - #103 Q1–Q7 ([decision](https://github.com/skycao/SYMH_global_Lean/issues/103#issuecomment-7169619520), R-048);
  - #105 AQ1–AQ6 ([decision](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7169759729), R-049);
  - #102 ([decision](https://github.com/skycao/SYMH_global_Lean/issues/102#issuecomment-7169760194), R-050).

  - The exact #102 text is approved and frozen (A-033), and so is the #105 text (A-034).
- **#106 claimed for Bjoern (2026-11-25).** The five inputs are frozen with A-034 as pathwise
  definitions from the noise path. Their probabilistic theory on one full-measure event, which
  the proof of `covariant_local_wellposedness_v1` uses, is complete (waves 36–47):
  - the size tail and the two-cutoff Cauchy bound. A 17-job dispatch plan covers the §10–§11
    stochastic estimates of every component of `enhancedDataSize` and `enhancedDataDistance`. A
    research scan wrote it and an independent review passed it: READY WITH FIXES, with fix F1 for
    Jobs 10a, 5 and 13.
    - The plan, scan and review fixes are in the git-ignored
      `formalization/candidates/Enhancement106/`. The #105 assembly plan is in `…/Assembly105/`.
    - **Landed (wave 39):** the shared interface `Stochastic/CutoffEnhancementDefs.lean`, the
      abstract tail lemma, and the third-chaos bound `Stochastic/CylindricalThirdChaosBounds.lean`.
    - **Landed (wave 40):** Job 1 (realizing the linear blocks), Jobs 2–3 (the classical equations
      on the common event, soft limits) and Job 14a (the algebra of the six derivative entries; no
      sign or factor discrepancy with the TeX).
    - **Landed (wave 41):** Job 4 (the full `Control` of the linear norm, the first completed size
      component) and Job 5 (the multipliers).
    - **Landed (wave 42):** Job 6 (the renormalized covariance defect).
    - **Landed (wave 43):** Job 10a (the paracontrolled mean defect, with its rate).
    - **Landed (wave 44):** Job 7 (the renormalized quadratic power), Job 11 (the centered
      cubic), and the Job 9 helper module `CutoffQuadraticWickJets`, which Job 11 imports.
    - **Landed (wave 45):** Job 8 (the renormalized cubic power), Job 12 (contractions (12)
      and (13)), and the weighted quadratic mean `cutoffQuadraticWeightedMean_bound` (TeX
      L11248–11256) with its Job 9 module `CutoffQuadraticMean`.
    - **Landed (wave 46):**
      - Job 9 (the quadratic fields) and Job 10b (the paracontrolled tensor);
      - the internal conditional assemblies of Job 14 (`…_of_contraction23`, given the fixed
        Job 13 conclusion) and Job 15 (`…_of_components`, given the fixed Job 9 and Job 14
        conclusions).

    - **Landed (wave 47):**
      - Job 13 (contraction (23), `cutoffDerivativeContraction23_control`);
      - the conditional Job 16 event and the #105 conditional provider;
      - the fixed Job 14, 15 and 16 theorems, as one-line applications in `…Two.lean` files;
      - the seal of `covariant_local_wellposedness_v1`.

      The #106 size-tail plan is complete.

  The classical linear equations are landed (wave 38, `Stochastic/CutoffLinearEquations.lean`,
  `Proofs.ae_cutoffLinearSum_classical_internal`). They hold on one a.s. event for every cutoff,
  in exactly the form of the premises of step 3b and the quadratic identity. They rest on the
  almost-sure smooth limits (wave 37).

  The quadratic identity is landed (wave 36, `LocalTheory/CutoffAnsatzQuadratic.lean`), given
  continuity of the linear field on positive times.
- **#100 and #97 claimed for Bjoern (2026-11-25).** For each, a research scan and an independent
  review returned READY WITH FIXES. The plans are in the session scratchpad.
  - **#97: every job of the reviewed plan is landed** (internal):
    - wave 1 (#608): the signed covariant Hessian identities (L2859–2871), the curvature endpoint
      (L3481), the covariant Nash inequality (L13063–13066);
    - wave 48: the gauge-covariant Gagliardo–Nirenberg–Sobolev inequality (L3420–3426), the curl
      integration by parts (L2842–2847), the scalar heat endpoint, energy equality and
      subsolution endpoint (L3430–3483).

    A source-facing anchor for the Hessian identities can still be proposed for statement review.
  - **#100: first wave landed** (wave 48, internal):
    - the first crossing and its lower bound;
    - Higgs Young absorption;
    - the least-integer selector;
    - supremum attainment;
    - the signed-indicator majorization;
    - the smooth curvature smallness;
    - adjacent time-scale arithmetic;
    - the near-YM scale with endpoint curvature, together with `capOf`.

    The critical path is the measurable deterministic preparation H7 (F-§11-prep), with an
    independently reviewed hybrid route. The identification gate passed: the same first-exit flat
    history is exposed and identified by short-slab contraction (about 2,500–4,450 lines). The
    H4 check found the local event downward-closed in its horizon (F-§11-stop).

    Wave 49 landed:
    - the groundwork (measurable Picard, time scales, cap);
    - the measurable smooth flow;
    - the measurable initial rough slab for the actual DeTurck force;
    - the first-exit flat-history companion.

    Wave 50 landed:
    - the threading of the flat history through `RoughBackgroundCurvatureBounds` and
      `RoughBackgroundPrescribedHorizon`;
    - the identification of the measurable slab solution with the estimate-carrying first-exit
      witness, including positive-time uniqueness (`Global/MeasurableRoughIdentification.lean`).

    Wave 51 landed:
    - the measurable covariant heat kernels for a measurable background family
      (`Global/MeasurableKernels.lean`);
    - H4, the ordinary certificate (`Global/OrdinaryCertificate.lean`). It contains the
      vocabulary, horizon restriction, downward closure, window bound, endpoint attainment and
      the stopping-time property of τ^{(L)}.

    H4 keeps two internal conditionals:
    - `hTestLim`: left lower-semicontinuity of the running linear-test norms, to be discharged
      from the lollipop pairing-continuity results;
    - `hadapted`: 𝓕_T-measurability of the certificate sections.

    Wave 52 landed (all internal):
    - H7 pieces: the measurable rough restart and terminal gauge
      (`Global/MeasurableRoughRestart.lean`, `Global/MeasurableTerminalGauge.lean`) and the
      measurable deterministic pair (`Global/MeasurableDeterministicPair{,Graph}.lean`);
    - C2, the full-range dyadic projection (`Global/OrdinaryDyadicProjection.lean`), still a
      candidate: the freeze review must settle the smooth-piece narrowing of `IsDyadicSum`;
    - H5, the restart response (`Global/OrdinaryRestartResponse.lean`). Its statement is repaired
      with two path conditions, because the reviewed version was false for arbitrary paths;
    - H13, the causal closed-step kernel (`Global/OrdinaryRestartCausalKernel.lean`);
    - the plan vocabulary `Split` and `IsPrepared` (`Global/OrdinaryPreparation.lean`).

    Wave 53 landed (all internal):
    - H7 is complete: `measurable_deterministic_preparation_internal_thm`
      (`Global/MeasurableOrdinaryPreparation.lean`, with `IsLAdmissible`);
    - H4 closure (`Global/OrdinaryCertificateClosure.lean`). The reviewed target was false
      without `IsInitialClassFlow … (2 * cap) … Bext`; the repaired version is proved. See
      F-§11-stop;
    - H8, the closed local solution (`Global/OrdinaryClosedStep.lean`, with `StepPath`,
      `IsClosedStep`, `PathwiseLinearFacts`).

    Wave 54 landed (all internal):
    - H6, the uniform rough-start norm moments (`Global/RoughRestartMoments{,Box}.lean`). The
      constants are made uniform by transferring the law of the tested Wiener rows from a
      reference process;
    - the C4 core, the pathwise remainder bounds for a closed step
      (`Global/OrdinaryRemainder.lean`, with `RemainderBounds`);
    - the C3 core, the exponential lifetime tail for a fixed preparation
      (`Global/OrdinaryLifetimeTail.lean`), with `∀ χ` first, because the sealed #106 tail
      exports choose their thresholds per cutoff.

    Wave 65 landed (internal):
    - the C5 interface, i.e. the concrete measurable causal restart maps
      (`Global/OrdinaryCloseAndSelect{,Two,…,Five}.lean`);
    - the **option-A stopping-time packet, proved unconditionally**
      (`ordinaryRestartAtWeak_internal_thm`, `Global/OrdinaryPacketWeak.lean`).

    Every clause of the reviewed C3–C7 packet is proved in Lean, with C6's slab bound in the
    √(2π) form. Freezing it as a source-facing anchor awaits author approval of the packet and of
    option A (F-§11-slab-constant).

    Wave 64 landed (internal): a provability check of the whole packet (`Global/OrdinaryPacketCheck.lean`).
    The packet `ordinaryRestartAt_candidates`, verbatim except for the option-A C6 clause, is proved
    from the C5 interface contract, keeping its quantifier order. Once the C5 interface lands, the
    option-A packet is unconditional.

    Wave 63 landed (internal conditional helpers): the stopped clauses of the C3–C7 packet, for
    every restart map family that satisfies the C5 interface conclusion
    (`Global/OrdinaryPacketC4C6.lean`, `Global/OrdinaryPacketC7.lean`).
    - C4, C7 (reading A) and the endpoint clause are proved.
    - The exact C6 candidate is false (F-§11-slab-constant); its option-A variant with
      `PreparedSlabBoundsWeak` is proved.

    Wave 62 landed (all internal): the C7 forecast majorant (`Global/OrdinaryForecastMajorant{,Two,…,Five}.lean`).
    It gives the fixed-history bound of `pr:expectation_one_step`, with a coefficient independent of the
    cap and the history. It also contains the re-quantified rough-jump estimate (C₀ first) and the
    uniform preparation selection (Krough before ε), which resolve the packet's quantifier order.

    Wave 61 landed (all internal):
    - C3 at a random stopped state (`Global/OrdinaryLifetimeAt{,Two,Three}.lean`): the conditional
      lifetime tail and stopping property, with a jointly measurable checkpoint event;
    - the C6 core (`Global/OrdinaryStepEnergy{,Two}.lean`): the mid-step energy inequality and the
      absolute replacement. Its proof applies the sealed §5 provider at exponent 2a, which absorbs
      F-§11-slab-constant (option A works in Lean);
    - a provability check of the source-facing C3 candidate (`Global/OrdinaryTauTailCheck.lean`):
      `tauTailAt_candidate` is proved verbatim, ready to freeze upon approval.

    Wave 60 landed (all internal):
    - the C7 quantitative rough-jump input (`Global/OrdinaryRoughJump{,Two,…,Seven}.lean`):
      `roughJumpForecastSquare_internal_thm` and the deterministic forecast budgets;
    - the jointly measurable forecast window rows (`Global/OrdinaryForecastRows.lean`), with a
      smoothness premise on the forecast Higgs field.

    Wave 59 landed (all internal): the C6 incoming basic bounds
    (`Global/OrdinaryAdjacentBasic.lean`, TeX `le:iteration_basic_bounds`). They are restated under
    the packet's parameter prefix: a counterexample showed the fixed-parameter contract false
    without the small-parameter hierarchy. They hold with the weak slab bounds and never use the
    √(2π) clause.

    Wave 58 landed (all internal): the C7 measurable actual iteration terms at random times
    (`Global/OrdinaryIterationTerms{,Two}.lean`). The research contract was false twice and is
    repaired by adding the Wiener hypothesis and the second-slab YM-flow premise.

    Wave 57 landed (all internal): H13 concrete. Four files `Global/OrdinaryCertificate{Measurability,MeasurabilityTwo,Size,SizeTwo}.lean`
    give measurable causal certificate sections and a measurable causal lifetime equal a.s. to
    `ordinaryLifetime`, and with them the adapted certificate and stopping-time property. This
    discharges H4's `hadapted`; F-§11-stop is resolved.

    Wave 56 landed (all internal):
    - the packet vocabulary (`Global/OrdinaryPacketVocabulary.lean`), a verbatim copy of the
      reviewed draft, definitions only;
    - the weak preparation selection (`Global/OrdinaryPreparationSelection.lean`). The exact
      `PreparedSlabBounds` is false by a factor √(2π); see F-§11-slab-constant;
    - the C7 signed conditional forecast transfer (`Global/OrdinarySignedForecast.lean`).

    Wave 55 landed (all internal):
    - H12's deterministic forecast (`Global/OrdinaryForecast.lean`, with `forecastIndex`,
      `forecastCap`, `forecastDecrease`). It needs `4 < γ₁`: without it the least-index clause is
      false;
    - the pathwise linear facts on all horizons, almost surely (`Global/OrdinaryPathwiseFacts.lean`);
    - the uniform C4 remainder with a common ε ceiling, and the identification of closed steps
      (`Global/OrdinaryRemainderUniform.lean`).

    In progress:
    - H13 concrete: the size observation is the last input; it also discharges H4's
      `hadapted`;
    - the shared packet vocabulary;
    - a scoping study of C7's rough-jump estimate.

    For Bjoern (author decision):
    - the stopping-time packet that restates C3, C4, C6, C7 and H12. The independent review was
      READY WITH FIXES, all applied, and the approval addendum is complete;
    - one question on C7's signed conditional expectation, with recommendation A.

    Bjoern decided both author readings, choosing A each time:
    - R-052: forecast measurability, with Dec★ ≤ Dec on agreement;
    - R-053: one cap threshold before both conclusions of the near-YM lemma.

    For #98, Bjoern decided to drop the T/8 gap in `cor:decrease_expectataion_mono` at L12974
    (R-054, F-§10-gap). A #98 freeze should use the corrected hypothesis.
- **Issue owners (2026-11-27).** Sky Cao holds #104 and #108. #98 and #95 are closed.
- **Toward `covariant_local_wellposedness_v1` (#105).** A gap analysis, independently audited,
  split the remaining work.
  - **Landed:**
    - wave 31: the canonical-family transfer and the closed-cylinder reconstruction;
    - wave 32: the deterministic block sums;
    - wave 33: the two assembly adapters, including the strong Higgs trace.
  - **Finding F-§8-rec, closed internally (wave 35).** The source omits the existence of the
    cutoff solution and its recovery from the fixed point. Both steps are landed:
    - 3a `Proofs.cutoffMildIdentity_of_localMap_fixedPoint`;
    - 3b `Proofs.isSYMHEpsSol_of_cutoffMildIdentity`.

    They take the #106 facts as premises: the linear equations, smoothness and the quadratic
    identity.
  - **Final assembly.** A research plan names six glue jobs (J1–J6) and the provider. It found no
    new source gap. The heat kernels for the canonical background come from the sealed ∃! anchors.
    - All six are landed:
      - wave 39: J1 (deterministic block finiteness), J2 (support of the frozen inputs and the
        capped linear sum) and J6 (the negative Hölder sum);
      - wave 40: J3 (the closed remainders), J4 (identifying the continuous linear versions with
        `cutoffLinearSum`) and J5 (from a guarded fixed point to `IsSYMHEpsSol`).
    - The provider landed in wave 47 (`LocalTheory/LocalAssemblyProvider{,Two}.lean`), and the
      anchor is sealed.

## Regularized SYMH uniqueness

The approved A-013 uniqueness theorem is sealed and exported by `YangMillsGlobal`. For two
actual solutions with common data and forcings, the registered provider controls the same
positive-slab adjoint uniformly as the cutoff goes to zero. Backward heat smoothing and the
negative Hölder initial traces make the terminal pairing vanish. The result supplies the
uniqueness input for the local and global comparisons.
[Issue #94](https://github.com/skycao/SYMH_global_Lean/issues/94) records the proof and landing.

## Shared norms and parameters for local theory

The 47 shared definitions approved in A-017 are exported by `YangMillsGlobal`.
Use the frozen `Params`, `CurvNorm`, and `Local` modules for #101, #105, #106,
and #107. The ordered covariant derivative words also remain available through
`Heat.IteratedCovariantKernelGradients`. Work on dyadic reconstruction, weighted
nonlinear estimates, and mixed-kernel bounds can proceed in parallel. The local
well-posedness statement and proof remain tracked by #105.
[Author approval](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7084245436)

## 2026-11-20 Phase 3 coordination

Sky Cao granted the lead Codex orchestrator standing authorization in the session
to commit locally and push its own task branches. The authorization applies to
the top-level agent's own branches under HARD RULE 7. Sky also authorized merging
PRs promptly after the checks in `CONTRIBUTING.md` §4 pass on the exact PR head
against current `main`. Author rulings, statement approvals, and other author
decisions remain with the authors.
Sky Cao authorized sealing ready, previously approved declarations. The lead
orchestrator uses discretion to batch related statement freezes and seals in one
landing gate, taking account of approvals, audits, and downstream dependencies.
Keep proof and review capacity close to fully used with independent work that is
ready to start. After each worker handoff or landing, check the available worker
and build capacity and the live issue assignments. Respect the machine's Lean
process limit. While a landing gate is active, keep monitoring until the result
is known, verify the tested head against current main, and land it promptly
under the standing authorization. Check GitHub periodically for collaborator
comments and PRs. Use available Claude or Codex workers on independent ready
proof or review work within the machine limits.

The root proof map and source extraction tasks are tracked in [#57](https://github.com/skycao/SYMH_global_Lean/issues/57).
All fourteen source extraction issues are closed. The last packet, [#60](https://github.com/skycao/SYMH_global_Lean/issues/60#issuecomment-7049838208),
supplies the abstract perturbed recursion and physical-time stopping estimates, including the
two filtration lags and the observation at the successor of the first crossing.
The combined graph is in [DEPGRAPH.md](DEPGRAPH.md), with its source inventory in
[DEPGRAPH_COVERAGE.md](DEPGRAPH_COVERAGE.md). The check requires every record to
be reachable from one of the four frozen roots. Explicit source gaps describe
additional proof obligations in the existing route. Lean proof status is tracked
in [PROGRESS.md](PROGRESS.md).
The graph has 1,238 nodes, 3,766 edges, and 2,130 source inventory entries.
The [independent topology review](audits/2026-11-20-topology-global-phase3.md)
records the accepted slice reviews and the whole-graph verdict.
The short-window comparison
in [#67](https://github.com/skycao/SYMH_global_Lean/issues/67#issuecomment-7047345833)
and the full β range in
[#68](https://github.com/skycao/SYMH_global_Lean/issues/68#issuecomment-7047989076)
have independently checked candidate arguments. Any change to the pinned
paper requires an author decision.

The [Lean proof campaign index #96](https://github.com/skycao/SYMH_global_Lean/issues/96)
lists 22 substantial batches, their scope, and dependencies through the two global theorems.
The collaborators and their agents choose the intermediate lemmas and internal work split.
The stochastic local construction is [#105](https://github.com/skycao/SYMH_global_Lean/issues/105),
with the enhancement in [#106](https://github.com/skycao/SYMH_global_Lean/issues/106).
The Stream B batch [#92](https://github.com/skycao/SYMH_global_Lean/issues/92)
has its energy identity and proof providers in [PR #113](https://github.com/skycao/SYMH_global_Lean/pull/113).
[PR #114](https://github.com/skycao/SYMH_global_Lean/pull/114) seals
`timeScale2_eq` and `timeScale_pos` together. The first uses compact-interval
smooth uniqueness from #48. The second uses the energy bound for every witness.
Wenhao's smooth-data flow provider landed in [PR #144](https://github.com/skycao/SYMH_global_Lean/pull/144).
The combined import was repaired in [PR #149](https://github.com/skycao/SYMH_global_Lean/pull/149),
and [PR #142](https://github.com/skycao/SYMH_global_Lean/pull/142) seals A-010 and completes #43.
Wenhao is assigned #44, #91 and #94. Check the live assignee fields before claiming a batch.

The smooth uniqueness batch [#48](https://github.com/skycao/SYMH_global_Lean/issues/48) is complete.
The circle kernel [#72](https://github.com/skycao/SYMH_global_Lean/issues/72), periodic C¹ space
[#79](https://github.com/skycao/SYMH_global_Lean/issues/79), and bounded convolution
[#80](https://github.com/skycao/SYMH_global_Lean/issues/80) are on `main`.
The two-torus product kernel [#84](https://github.com/skycao/SYMH_global_Lean/pull/84),
the DeTurck expansion [#109](https://github.com/skycao/SYMH_global_Lean/pull/109),
the weighted Volterra estimate [#78](https://github.com/skycao/SYMH_global_Lean/pull/78),
the formal adjoint [#76](https://github.com/skycao/SYMH_global_Lean/pull/76), and
the kernel uniqueness lemmas [#74](https://github.com/skycao/SYMH_global_Lean/pull/74)
passed the full landing gate and merged. The mollifier witness provider landed
through [#110](https://github.com/skycao/SYMH_global_Lean/pull/110). The public
`mollifierClass_nonempty` theorem is sealed with this provider.

The flat heat evolution and Duhamel batch is [#90](https://github.com/skycao/SYMH_global_Lean/issues/90).
The covariant-kernel existence batch is [#88](https://github.com/skycao/SYMH_global_Lean/issues/88).
Its argument is planned in
[proofs-covariant-heat-kernels.md](source-notes/proofs-covariant-heat-kernels.md).

The current proof batches and gate reports are recorded in [PROGRESS.md](PROGRESS.md).
The stopped Wiener law is complete through [PR #119](https://github.com/skycao/SYMH_global_Lean/pull/119).
The actual positive-gap evolution has a continuous spatial kernel with uniqueness and
composition through [PR #133](https://github.com/skycao/SYMH_global_Lean/pull/133).
Joint kernel `C¹` and joint mild solution smoothness on closed slabs are on main through
[PR #140](https://github.com/skycao/SYMH_global_Lean/pull/140). Both A-008 covariant kernel
existence and uniqueness theorems are sealed through
[PR #146](https://github.com/skycao/SYMH_global_Lean/pull/146), which extends the actual
kernel to joint smoothness on the full approved positive-gap domain. The two rough-data
propagators are sealed in [#89](https://github.com/skycao/SYMH_global_Lean/issues/89).
They use the prescribed little negative Hölder data and prove uniqueness in the frozen
class on every positive slab.
The #99 Fourier coefficient and smooth-test decay estimates are available through
[PR #132](https://github.com/skycao/SYMH_global_Lean/pull/132), and finite-order Fourier density,
norm separation, and uniformly bounded test pairing are available through
[PR #139](https://github.com/skycao/SYMH_global_Lean/pull/139).
The little negative Hölder completion and both approved A-007 gauge actions are
available through [PR #147](https://github.com/skycao/SYMH_global_Lean/pull/147),
which completes [#99](https://github.com/skycao/SYMH_global_Lean/issues/99).
The distributional diamagnetism and flat heat comparison with forcing are on main through
[PR #137](https://github.com/skycao/SYMH_global_Lean/pull/137). The fixed-input lifetime
criterion is available through [PR #130](https://github.com/skycao/SYMH_global_Lean/pull/130).
The admissible restart timescale and joint measurability of capped certificate lifetimes
are available through [PR #136](https://github.com/skycao/SYMH_global_Lean/pull/136).
The cylindrical integral interfaces, initial-face L² limits and continuous versions are
available through [PR #129](https://github.com/skycao/SYMH_global_Lean/pull/129) and
[PR #134](https://github.com/skycao/SYMH_global_Lean/pull/134). Varying cutoffs, Gaussian
moments, and simultaneous continuous modifications under a row-increment bound are on main
through [PR #141](https://github.com/skycao/SYMH_global_Lean/pull/141).
The [campaign index](https://github.com/skycao/SYMH_global_Lean/issues/96) and
the live pull requests give the current work and landing queue.

## Session 11 (2026-11-19): proof tasks for the Yang–Mills gradient flow

At Sky Cao's request (Wenhao Zhao proposes to fill in sorries "discussing existence of the gradient
flow"), the deferral of `DRAFT_SORRY` proofs is lifted for `existsUnique_isSmoothYMFlowFrom` (A-010)
and `isInitialClassFlow_unique` (A-009); recorded in `ROADMAP.md` (paragraph after the stream
list). Posted as `skycao`: label `proofs`, tracking issue **#42** (nested under #11), tasks **#43**
(smooth data) and **#44** (low-regularity uniqueness), both claimed by Wenhao Zhao by self-assignment. Each task: stage 1 a proof plan in `formalization/source-notes/proofs-*.md`; then **the
lead orchestrator fixes each helper statement, elaborates it on `main` and posts it on the task
issue**; stage 2 the Lean code in new modules under `YangMillsGlobal/YMFlow/` plus the provider.
Smooth-data uniqueness goes in a shared helper module (HARD RULE 4). Models: Opus 5.5 by default,
Fable 5.2 if too hard, Sonnet 5.5 routine (Sky Cao); ChatGPT/Codex equivalents in #42 (GPT-6.2
Astra / Sol, names as of 2026-11-19). Sealing (frozen body, manifest `SEALED`, root import, check_all,
independent seal audit) stays with the lead orchestrator. **Meanwhile Stream B landed** (PR #46,
A-015, R-030; released by Bjoern Bringmann, #17 closed, PR #47; section "Stream B" below). Its two
`DRAFT_SORRY` theorems `timeScale2_eq`, `timeScale_pos` can only be proved once A-010 is PROVED
(HARD RULE 4), so #43 now gates them too. `thm:global_hard` is unblocked (main line below).

**Stage 1 reviewed (2026-11-19).** Wenhao Zhao (`zhaowenhao0205`, assigned to #43 and #44) pushed
both plans to branches `work/43-smooth-ym-flow` (`e4219e1`) and `work/44-initial-class-flow-unique`
(`fb7a7e7`); no PRs yet (asked to open them). Both accepted in outline (review comments on #43 and
#44; signs checked against the frozen `covD`, `curvature`, `covDivCurvature`,
`IsSmoothGaugeActionConn`). Route for smooth data: DeTurck + C¹ Picard + gauge ODE, 2D
continuation by maximum-principle bounds on |F|, |∇F|, |∇²F|, uniqueness by an energy estimate on
(B − B', F − F'). #44 scope reduced to the uniqueness actually asserted: the endpoint
𝒞^{2−2κ} gauge regularity, the standalone rough DeTurck existence and plan §5 are out of scope;
Wenhao's observation that L6613 gives boundedness but not continuity at t = 0 was checked by
the lead on 2026-12-03 and is recorded as F-§5-picard (#697 C4). **Stage 2, batch 1 = #48** (sub-issue of #43):
fixed statements (elaborated against `main` `3f502f4`) for `YMFlow/{Bracket, TorusCalculus,
Curvature2d, CovariantIntegral, SmoothUniqueness}.lean`, ending in the shared
`isYMFlowOn_Icc_unique`; it uses the frozen `covLap` (A-008), so no new definitions module was
needed, and it may start before the stage-1 PRs merge. **Next:** verify and merge #48 PRs as they
arrive (build, exact-type check, `#print axioms`, `check_all.sh`); land the stage-1 PRs; fix the
next #43 batch (orchestrator-owned `YMFlow/Defs.lean` for `flatLap`, `divFlat`, `deturckRhs`,
`IsDeTurckOn`, `ConnC1Bound`; early briefs for persistence of smoothness and the heat kernel;
`scalarHeatComparison` by the elementary maximum principle); #44's statements after #48.

## RESUME HERE: main line (session 10, updated in session 11, 2026-11-19)

**Update (session 11, after Stream B).** All five streams are closed with their statements
complete; no stream orchestrators. Next free numbers: **R-031, A-016** (#11). The main line's
next statement task is **`thm:global_hard`**, now unblocked (item (3) below; not started). Drafting notes from Stream B (audit F5, F7,
`PROGRESS.md`, Stream B paragraph): item (iv) must assert smoothness of A⁺, Φ⁺ (`covEnergy` takes a
finite junk value on non-smooth A); parenthesize each `⨆ m ≥ 1` in item (v); parameters as in
R-027 (9). The proof work running now is the Yang–Mills flow (session 11 above).

**State (session 10).** `thm:global_soft` is **frozen** and on `main` (A-014, R-029; PR #40 merged as
`656091f`, branch deleted, landing lock on #11 released; the #11 index description has a new
"Global theorems" section). No open work branches or PRs of the lead orchestrator besides this
records update; **no stream is claimed** (Sky Cao, 2026-11-19: "Don't claim any other work
yet."). Under `Frozen/Main/`: `IsSYMHLimitOn` (item (i) on one interval) and
`IsGlobalSYMHSol` (items (i)–(ii), stopping times, adaptedness, every-ω path regularity; **shared
with `thm:global_hard`**), SEALED and re-exported by the root; `global_soft` `DRAFT_SORRY` with an
empty quarantined provider `Proofs/Main/GlobalSoft.lean`. Key design points (R-029): ∀ S,
∀ᶠ ϰ in 𝓝[>] 0, ∃ C, ∀ probability space with a **right-continuous and complete** filtration
(completeness added after audit F1: stopping times may accumulate on a null event) and noise,
∀ data, ∀ ρ ∈ 𝒫, ∃ (A, Φ, t_m). Proof obligations: `PROGRESS.md` (main theorems paragraph). Next
free numbers then: R-030, A-015 (now R-031, A-016).

**Next.** (1) Done: PR #40 merged, lock released, branch deleted, #11 updated. (2) **Stream B**
(#17; orchestrated and released by Bjoern Bringmann, #17 closed): 𝖤, T^{(1)}, T^{(2)}, global covariant Hölder norms — done,
frozen 2026-11-19 (R-030, A-015, PR #46; section "Stream B" below).
(3) `thm:global_hard`, **unblocked** since Stream B's freeze: R-027 (9) prefix in full; items (i)–(ii) by
`IsGlobalSYMHSol` verbatim with ρ before the ∃ and the same completeness hypothesis (re-audit
N4); items (iii)–(v) from Stream B (`Frozen/SmoothData/`, with the F5, F7 notes above). (4) Then the proofs of the `DRAFT_SORRY` theorems
(`ROADMAP.md`, "State"), except the two Yang–Mills flow theorems, whose proofs are already under
way (#42; session 11 above).

**Session 10 in brief.** Candidate `MainSoft.lean.txt` drafts 1–3 (audit F1 → completeness;
F2, F3, F5, N2 applied); walkthrough; A-014 on draft 3 (`9e67e68a…e90c`); traces on PR #40; freeze
with reduction check OK and ABI hashes computed twice. Details in `PROGRESS.md` (integration
log) and the two audits of 2026-11-19.

## Session 9 (2026-11-18, kept for reference)

**State.** Stream C landed overnight (PR #36, `ef11200`: R-027, A-012; Bjoern Bringmann released
the stream and closed #18). At Sky Cao's request the lead orchestrator claimed **Stream E** on #20
(records update PR #37), wrote the source notes, recorded Sky Cao's answers as **R-028**, and had
the E1 layer approved as **A-013** and frozen under `Frozen/SYMHEps/` (PR #38: 9 SEALED definitions,
1 `DRAFT_SORRY` theorem `isSYMHEpsSol_unique`). **Stream E's statements are complete.** Next free
numbers: R-029, A-014.

At Sky Cao's request Stream E was then released and #20 closed (issue descriptions of #20 and #11
updated; this records PR copies the release into `CONTRIBUTING.md` §1 and this file).

**End of session 9 (superseded by the session-10 paragraph below).** Branch
`formalization/main-theorems-source-notes` (then local only, at Sky Cao's request) held
`formalization/source-notes/main-theorems.md`: source notes for `thm:global_soft` with Sky Cao's
answers to Q1–Q12 (all answered; not yet a ruling, no GitHub trace yet) and an elaborated Lean
skeleton (§4; to be updated with the answers: ∀ S first, ∃ C(p) before ∀ ρ ∈ 𝒫 before
∃ (A, Φ, t_m); adaptedness plus sure left-continuity with right limits in 𝒞^{−κ}; no completeness
assumption; item (i) in construction order: ∃ g_{m+1} and data (A⁺, Φ⁺) = g_{m+1}•(A(t_m), Φ(t_m))
in ℐ_T, approximations from (A⁺, Φ⁺), which is also the right limit). Next: turn the skeleton into a candidate, independent audit, walkthrough.

**Session 10 (2026-11-19).** Candidate written and elaborated: `formalization/candidates/MainSoft.lean.txt`
(git-ignored) draft 1, sha256 `c921d249fe54dfd517c42dd11f71a8f582809f03f92744af869e3938e0eb1648`:
`IsSYMHLimitOn`, `IsGlobalSYMHSol` (shared with the hard theorem), `global_soft` (`DRAFT_SORRY` on
freezing). Pre-approval audit (`audits/2026-11-19-preapproval-main-soft.md`): FIX REQUIRED, F1 =
every-ω path regularity unreachable on the null event where the t_m accumulate, without a complete
filtration. Sky Cao: "Let's go with completeness." Draft 2, sha256
`43356332ce0c7c71d4d203a69fad45a0c99e6cf86f1750a3895875fb0f35c5d5`: completeness hypothesis
`∀ s : Set Ω, P s = 0 → MeasurableSet[𝓕 0] s` in `global_soft`, F2 line ranges, F5 renames
(`Ap Φp qK pK`), R-029 cited. R-029 (Q1–Q12 + completeness) recorded in `RULINGS.md`, GitHub
trace pending. F4 (sup attainment in `defn:tau_L`, R-028 (2) near s = 0) to go into the proof
obligations in `PROGRESS.md` at landing. Delta re-audit of draft 2: PASS WITH NOTES
(`audits/2026-11-19-delta-reaudit-main-soft-draft2.md`); N2 applied as **draft 3**, sha256
`9e67e68a554f8ee36c87978532f464cff4886d0e346d2887a1ce99edf810e90c` (docstring line break only).
Walkthrough done; Sky Cao: "Ok, I approve the draft." → **A-014** (draft 3). R-029/A-014 reserved
and landing lock taken on #11; branch pushed with a PR holding the exact candidate; R-029 and A-014
traces posted there (Sky Cao: "Please do 1-3."). Next: freeze (`IsSYMHLimitOn`,
`IsGlobalSYMHSol` SEALED; `global_soft` `DRAFT_SORRY` with empty provider), records (`PROGRESS.md`
proof obligations: F4, N3, measurability of item (iii) via `gaugeInvNorm_wellDefined` and a
measurable witness; N4: the hard theorem carries the same completeness hypothesis), gate, then
merge with Sky Cao's go-ahead and release the lock.

**Next (as of session 9; superseded above).** (1) Done: Stream E released, #20 closed. (2) Stream B
(#17), unclaimed. (3) Draft the main theorems (done for `thm:global_soft` in session 10).

## End of session 8 (2026-11-17, kept for reference)

**State.** `main` is clean after PRs #32 (Stream D), #33 (hand-off), #34 (R-025) and the R-026
PR; no open work branches or PRs of the lead orchestrator, no pending GitHub traces. Everything frozen is on `main` and passes
`scripts/check_all.sh` (76 project modules in the root closure, 61 SEALED anchors, 9 `DRAFT_SORRY`
theorems). This session's rulings and approvals (R-022…R-024, A-009…A-011) all have their
GitHub traces (R-017).

**Frozen so far (statements only; Phase 2 = state `thm:global_soft` and `thm:global_hard`):**

| Layer | Approval | Where | Contents |
|---|---|---|---|
| 1–3, 4a, 4b | A-003…A-007 | `Frozen/Setting`, `Analysis`, `Noise`, `Gauge` | setting, 𝒞^α, noise, gauge group and actions |
| Heat (stream A) | A-008 | `Frozen/Heat` | Δ_A, kernels 𝔭_B, 𝔮_B, propagators e^{sΔ_A}, e^{sΔ^F_A} |
| Initial class (stream A) | A-009 | `Frozen/Initial` | YM flow from rough data, covariant Hölder norms, ℐ_T |
| Smooth flow (stream A) | A-010 | `Frozen/Initial` | YM flow B⁺ = Ψ(A⁺) from smooth data |
| Gauge-invariant norm (stream D) | A-011 | `Frozen/InvNorm` | ‖·‖_{cov,−κ} |
| Constants and parameters (stream C) | A-012 | `Frozen/Renorm`, `Frozen/Params` | 𝒫, ρ_ε, 𝐁, Casimir maps, σ², C_ρ, C^A_ρ, C^Φ_{ρ,ε}, κ = ϰ⁶⁴, r = ϰ^{−128} |
| Noise approximations, SYMH-ε (stream E) | A-013 | `Frozen/SYMHEps` | pairing, pathwise noise integral, ξ_{B,ε}, ζ_{B,ε} (`IsNoiseApprox`), noise components, ∇_A^*, SYMH-ε right-hand sides and solution predicate; uniqueness theorem (`DRAFT_SORRY`) |
| Smooth-data quantities, global norms (stream B) | A-015 | `Frozen/SmoothData` | 𝖤 (`covEnergy`), T^{(1)}, T^{(2)} (`timeScale1`, `timeScale2`), global covariant Hölder norms; witness independence of T^{(2)} and positivity of the horizon (`DRAFT_SORRY`) |

**Streams** (GitHub index #11, as of 2026-11-18): A **closed** (#16), C **closed** (#18,
statements complete; released by Bjoern Bringmann), D **closed** (#19); E (#20) **statements
complete, closed** (A-013; released by the lead orchestrator); B (#17) **statements complete, closed**
(A-015, 2026-11-19; released by Bjoern Bringmann). The 14 `DRAFT_SORRY` theorems' proofs (11 +
`global_soft`, 2026-11-19, + `timeScale2_eq`, `timeScale_pos`, 2026-11-19) are deferred until both main theorems are stated
(`ROADMAP.md`, "State").

**Several orchestrators (R-025, R-026).** A stream is worked on only by the author who claimed it
(or was designated): claim on the tracking issue **before** any work, first claim wins, release by
comment, reclaimable after 3 weeks without activity (`CONTRIBUTING.md` §1.2). Every landing that
touches a shared file (manifest, root module, `DEPGRAPH.md` hash, `RULINGS.md`, `PROGRESS.md`,
`HANDOFF.md`) follows `CONTRIBUTING.md` §4.1: reserve R-/A- numbers on #11 (next free: R-029,
A-014), take the landing lock on #11, rebase on `main`, regenerate shared entries, re-run the gate,
merge, release the lock.

### Stream C (closed; orchestrated by Bjoern Bringmann 2026-11-17 to 2026-11-18)

Released by its orchestrator on 2026-11-18 (statements complete; #18 closed). Scope: the parameter hierarchy κ, r,
γ₀, γ₁, γ₂ = 3, ε₀ (`\logtimestep`), δ_step (`\stepupperbound`), T₀ (L2491–2526, L15367; R-010),
and the mollifier class 𝒫, ρ_ε, renormalisation constants σ²_{ρ,ε}, C_ρ, Casimir and
renormalisation operators (L1679–1690, L1758–1770, L3303).

**State (2026-11-17, PR #36).** Source notes `formalization/source-notes/stream-c.md`; the
authors' design answers Q1–Q10 are ruling **R-027** (Bjoern Bringmann). Layer approved as
**A-012** (candidate `Renorm.lean.txt` draft 2, `de924ae6…38dd`; pre-approval audit PASS WITH
NOTES, delta re-audit PASS) and frozen under `Frozen/Renorm/` and `Frozen/Params/`:
12 SEALED definitions (`mollifierClass`, `rhoEps`, `bil`, `casimirGG`, `casimirGV`, `casimirVG`,
`sigmaSq`, `cRho`, `renormA`, `renormPhi`, `kappaOf`, `rOf`), 3 PROVED theorems (`inner_bil`,
`bil_unique`, `casimir_basis_indep`; providers under `Proofs/Renorm/`) and 1 `DRAFT_SORRY`
(`mollifierClass_nonempty`, empty quarantined provider).

**For the main theorems (R-027 (9)).** Prefix of `thm:global_hard`:
`∀ᶠ γ₀ in 𝓝[>] 2, ∀ᶠ γ₁ in 𝓝[>] 4, ∀ᶠ ϰ in 𝓝[>] 0, ∃ ε₀, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧
∀ᶠ δ in 𝓝[>] 0, …` with κ = `kappaOf ϰ`, r = `rOf ϰ`, γ₂ = 3, δ_step = δ; `thm:global_soft` only
needs κ. Item (i) quantifies over ρ ∈ `mollifierClass` and takes the limit along ε = 2^{−k}
(R-027 (3); never through ε = 0, audit F5).

**Notes for Streams B and E (audit F4, F6).** Stream B can start now: 𝖤, T^{(1)}, T^{(2)} take
their parameters as explicit real arguments. Stream E: SYMH-ε uses `bil`, `renormA`, `renormPhi`
(types `𝔤 →ₗ[ℝ] 𝔤`, `V →ₗ[ℝ] V`; its constants slot should match), and ρ′_ε =
`deriv (rhoEps ρ ε)` must only be evaluated at t ≥ 0 (ρ is unconstrained on (−∞, 0)).

**Next for Stream C.** The proof of `mollifierClass_nonempty` (witness
`Real.smoothTransition (· - 1)`; needs explicit bounds on its first 20 derivatives, audit F3) is
deferred with the other `DRAFT_SORRY` proofs. Otherwise Stream C's statements are done; the
remaining C2 work is applying the R-027 prefix when the theorems are drafted.

### Stream E (closed; orchestrated by the lead orchestrator on 2026-11-18)

Claimed on #20 at Sky Cao's request and released the same day (statements complete; #20 closed). Scope: noise approximations ξ_{B,ε}, ζ_{B,ε}, SYMH-ε and its
solution map (L1692–1720, R-015; hardest design).

**State (2026-11-18, PR #38).** Source notes
`formalization/source-notes/stream-e.md`; Sky Cao's answers to Q1–Q10 are ruling **R-028**
(trace on PR #38). Layer approved as **A-013** (candidate `StreamE.lean.txt` draft 2,
`523334ad…d46d`; pre-approval audit PASS WITH NOTES, F1 not adopted) and frozen under
`Frozen/SYMHEps/`: 9 SEALED definitions (`pairKernel`, `noisePathIntegral`, `IsNoiseApprox`,
`noiseConn`, `noiseHiggs`, `covCodiff`, `symhEpsRhsConn`, `symhEpsRhsHiggs`, `IsSYMHEpsSol`) and
`isSYMHEpsSol_unique` (`DRAFT_SORRY`, empty quarantined provider under `Proofs/SYMHEps/`; no proof
in the source, audit F3). Main outcomes of R-028: noise integrals as improper pathwise
limits r ↓ 0 of integrals by parts over [r, t] (the source-derivative loss of
`prop:qB-mixed-derivatives-ptwise-bounds` leaves absolute convergence at s = 0 unproved); ξ_{B,ε},
ζ_{B,ε} as a predicate, existence asserted in the main theorems; kernels and background as
arguments; SYMH-ε solution class with sup t^{κ/2}‖Φ_ε‖_∞ < ∞ and sup ‖A_ε − B‖_∞ < ∞, plus a
`DRAFT_SORRY` uniqueness theorem; no solution map; the main theorems say "a solution exists and
every solution converges". **Statements complete.** Owed by the main theorems (audit F4,
`PROGRESS.md`): a.s. existence and smoothness of the forcings, existence of the ε-solutions.

### Stream B (closed; orchestrated by Bjoern Bringmann on 2026-11-18/19)

Claimed by Bjoern Bringmann (`bbringmann`) on
[#17](https://github.com/skycao/SYMH_global_Lean/issues/17#issuecomment-6997731196) (R-026) and
released by him on 2026-11-19
([release](https://github.com/skycao/SYMH_global_Lean/issues/17#issuecomment-7019831896); statements
complete; #17 closed; remaining proofs described in the
[note on #17](https://github.com/skycao/SYMH_global_Lean/issues/17#issuecomment-7019831043)). Scope: 𝖤, T^{(1)}, T^{(2)} (L1965–1998) and the global covariant Hölder norms (L13363–13373).

**State (2026-11-19, PR #46).** Source notes `formalization/source-notes/stream-b.md`; Bjoern
Bringmann's answers to Q1–Q9 are ruling **R-030** (trace on PR #46). Layer approved as **A-015**
(candidate `StreamB.lean.txt` draft 3, `5f4d1106…7bb0`; pre-approval audit PASS WITH NOTES, EXCESS
0) and frozen under `Frozen/SmoothData/`: 5 SEALED definitions (`covEnergy`, `timeScale1`,
`timeScale2`, `globalCovHolderNormCurv`, `globalCovHolderNorm`) and 2 `DRAFT_SORRY` theorems
(`timeScale2_eq`, `timeScale_pos`; empty quarantined providers under `Proofs/SmoothData/`). Main
outcomes of R-030: values in ℝ≥0∞ with literal `if … = 0 then ⊤` drop-out branches (R-023 (1));
`eLpNorm` w.r.t. Lebesgue measure on 𝕋²; T^{(2)} in the L1995 form, a function of A⁺ (infimum over
the smooth flows from A⁺, ⊤ if none) with `timeScale2_eq` making the witness irrelevant; the global
norms with B⁺ as a witness infimum on the horizon (T^{(1)} ∧ T^{(2)})(A, 0), passed as `.toReal`.
**Statements complete.** Owed (audit F4, F6, `PROGRESS.md`): the energy identity, two elementary
smoothness facts, optional witness-independence theorems for the norms. Both theorem proofs wait
for `existsUnique_isSmoothYMFlowFrom` (#43; HARD RULE 4). **For `thm:global_hard`** (F5, F7): item
(iv) must assert smoothness of A⁺, Φ⁺; parenthesize each `⨆ m ≥ 1` in item (v).

### Stream F (closed; orchestrated by Bjoern Bringmann on 2026-11-19)

Claimed by Bjoern Bringmann (`bbringmann`) on
[#51](https://github.com/skycao/SYMH_global_Lean/issues/51#issuecomment-7020928176) (R-026) and
released by him on 2026-11-19
([release](https://github.com/skycao/SYMH_global_Lean/issues/51#issuecomment-7026773368); statement
complete; #51 closed; remaining proof described in the
[note on #51](https://github.com/skycao/SYMH_global_Lean/issues/51#issuecomment-7026772948)). Scope:
the exact statement of `thm:global_hard` (L2229–2249); new modules under `Frozen/Main/` and
`Proofs/Main/` for this theorem only.

**State (2026-11-19, PR #54).** Source notes `formalization/source-notes/main-hard.md`; Bjoern
Bringmann's answers to Q1–Q10 are ruling **R-031** (trace on PR #54). Layer approved as **A-016**
(candidate `StreamF.lean.txt` draft 2, `d2274195…3a3e`; pre-approval audit PASS WITH NOTES, F1–F10,
EXCESS 0) and frozen under `Frozen/Main/`: the SEALED predicate `IsSmoothRoughSplit` (item (iii),
re-exported by the root) and the `DRAFT_SORRY` theorem `global_hard` (empty quarantined provider
`Proofs/Main/GlobalHard.lean`). Main outcomes of R-031: the parts are distribution-valued processes
in L^∞_{t,loc}𝒞^{−κ} with smooth representatives fA, fΦ at the t̃_m (`IsRepresentedBy`,
`ContDiff ℝ ⊤ (· ∘ torusProj)`), 𝓕_{t̃_m}-measurable at t̃_m; a.e.-measurability of the quantities
inside E; the data-dependent sup bound is a function C′(A₀, Φ₀, p) (stronger than `global_soft`'s
finiteness, audit F9); one data-independent C(p) for the limsup in (iv) and for (v). **Statement
complete; with it all Phase 2 statements are frozen.** Owed (audit F6, `PROGRESS.md`): the
measurability obligations (a)–(c), shared with the `global_soft` and Stream B obligations. The proof
of `global_hard` in practice waits for `existsUnique_isSmoothYMFlowFrom` (#43).

**Session 8 in brief** (details in `PROGRESS.md`): A-009 (PRs #29, #30), R-023 + A-010 (PR #31:
the global norms moved to stream B; stream A closed), R-024 + A-011 (PR #32: stream D closed; its
audit caught a `⨆`-parse error, now a playbook check). The `lean-lsp` MCP server works (ripgrep
installed); the `lean4` plugin is installed but `AGENTS.md` overrides it (Playbook).

## Session 7 state (kept for reference)

- Branch `formalization/stream-a-initial-class` (pushed), draft PR "Stream A #28" holding the
  exact candidate. Issues: #27 (A3, source notes: done on this branch), #28 (A4, draft), both
  under the Stream A tracking issue #16.
- Candidate: `formalization/candidates/InitialClass.lean.txt` (git-ignored), **draft 2, sha256
  `89aba04074a3b7b34443c40e2389402a48dfe932be0073f70054624267b72b5d`**. If the file is missing
  (other machine), recover it from the draft PR:
  `mkdir -p formalization/candidates && gh pr view formalization/stream-a-initial-class --json body --jq .body | awk '/^````lean$/{f=1;next} /^````$/{f=0} f' > formalization/candidates/InitialClass.lean.txt`
  and check the sha256. Declarations: `IsYMFlowFrom` (now with `0 < T`), `IsInitialClassFlow`,
  `covDOneForm`, `covHolderNormOf`, `covHolderNorm`, `covHolderNormCurv`, `InitialClass`, and the
  theorem `isInitialClassFlow_unique` (to be frozen `DRAFT_SORRY`, proof deferred).
- Source notes `formalization/source-notes/stream-a-initial-class.md`; Sky Cao's answers are
  ruling **R-022** (recorded in `RULINGS.md`; **GitHub trace still pending**: post it on the
  draft PR with Sky Cao's go-ahead, as for R-021).
- Audit `formalization/audits/2026-11-16-preapproval-initial-class.md`: draft 1 one FIX REQUIRED
  (F1: degenerate for T ≤ 0), fixed in draft 2 (`0 < T` in `IsYMFlowFrom`); delta re-audit PASS;
  EXCESS 0; the uniqueness theorem judged true; the ROADMAP safeguard re-check of propagator
  uniqueness found no gap.
- **Where we stopped:** the full line-by-line walkthrough of draft 2 was given to Sky Cao (§1–7:
  the three predicates, `⨆`/`⨅`, `ℝ≥0∞`, `‖·‖ₑ`, weights, the ⨅ over propagations giving ⊤ when
  none exists, κ vs α, the uniqueness theorem). Sky Cao has not yet asked questions or approved.
- **Next:** answer any questions; on approval (A-009 by hash), post the R-022 trace and the
  approval trace on the draft PR (go-ahead needed), then freeze with the heat-layer recipe
  (`PROGRESS.md`, heat-layer freeze entry): directory `Frozen/Initial/` (suggested), 7 SEALED
  definition modules re-exported by the root, 1 `DRAFT_SORRY` theorem with an empty provider under
  `Proofs/Initial/`; `#min_imports` per declaration with `#print` separators; reduction check;
  ABI hashes twice; manifest entries by a scratch script, inserted with Edit; `DEPGRAPH.md`
  `FROZEN_MANIFEST` hash; `lint_graph.sh --reviewed --check`; `scripts/check_all.sh`. Then
  close #27/#28, and continue with the remaining statements (`ROADMAP.md`).

## Current state (session 7) — READ THIS FIRST

- A-007: Sky Cao approved the layer-4b candidate (sha256 `3e2c2b7f…5a43`); GitHub trace
  [PR #13 comment](https://github.com/skycao/SYMH_global_Lean/pull/13#issuecomment-6920178051).
- Frozen under `mathlib_project/YangMillsGlobal/Frozen/Gauge/`: SEALED definition anchors
  `IsSmoothGaugeActionConn`, `IsGaugeActionConn`, `IsGaugeActionHiggs` (re-exported by the root);
  `DRAFT_SORRY` theorem anchors `existsUnique_isGaugeActionConn_v1`,
  `existsUnique_isGaugeActionHiggs_v1` (FROZEN_UNPROVED; providers under `Proofs/Gauge/` are
  empty and quarantined; never import the anchors or providers elsewhere). Reduction check OK,
  CHECK-ALL OK, `kernel_replay.sh --full` KERNEL-REPLAY OK; details in `PROGRESS.md` (session 7).
  Merged in PR #13; merged branches deleted (only `main` remains besides the current branch).
- R-019 (replay policy): `scripts/check_all.sh`'s kernel replay is now ONE `leanchecker --fresh`
  replay of the root closure (from Lean, `scripts/root_closure.py`) plus per-module replays of the
  modules outside it; `--full` is an alias. New guard rules: every SEALED anchor in the root
  closure; DRAFT anchors import only their provider (plain `import`) and root-closure modules (add
  a draft statement's Mathlib imports to the root); one import per line; root module only
  imports. Gate ~4 min. Option (b) (hash-skipping) was withdrawn after measurement; see R-019 and
  `audits/2026-11-16-replay-policy.md`. R-019 trace: PR #14 comment by `skycao`; merged with
  Sky Cao's go-ahead ("Yes, please do 1, 2, and 3").
- Roadmap updated (`ROADMAP.md`; issue #11's description refreshed from it, PR #15) and release checklist written
  (`formalization/RELEASE-CHECKLIST.md`; one author's approval suffices for a release, R-020).
- GitHub coordination (2026-11-16, at Sky Cao's request): issue #11 is the index; tracking
  issues per stream A #16, B #17, C #18, D #19, E #20 (labels `tracking`, `stream:A`…`E`), nested
  under #11; task issues nested under their stream (Stream A: #21 source notes, #22 draft, both
  assigned to `skycao`). Only the orchestrator updates tracking-issue status. Merged branches
  are deleted after every merge without asking (Sky Cao, standard process; `CONTRIBUTING.md` §4).
- Stream A #21 done locally: `formalization/source-notes/stream-a-heat.md`; Sky Cao's answers to
  its questions are ruling R-021 (propagators relative to the given flow B; u(0) = u₀ in 𝒞^{−κ};
  weighted bounds and C⁰_t𝒞^{−κ} allowed in the solution class; ∃! on the domain; kernels need
  B only on [s,t], s = 0 not needed; noise integrals pathwise; joint smoothness on {s<t};
  Δ_{B(t)} componentwise, (F_Bψ)_i = Σ act(F_iℓ)ψ_ℓ). Landed in PR #24 (closes #21); R-021
  trace on PR #24.
- Stream A #22 drafted and audited (branch `formalization/stream-a-heat-draft`, records
  committed and pushed at Sky Cao's request, draft PR open): candidate `formalization/candidates/HeatLayer.lean.txt` (git-ignored) draft 4, sha256
  `7b749540928f938e16d8647658333aefb33d6be4fa9101ec4cd4269a9d485243` (draft 3 added `covLapCurv`
  at Sky Cao's request; delta re-audit PASS); audit
  `audits/2026-11-16-preapproval-heat-layer.md` (no blocking findings; Sky Cao kept F1 and F3 as
  drafted). The exact candidate is in the description of the draft PR from this branch; recover
  it with `gh pr view formalization/stream-a-heat-draft --json body --jq .body | awk '/^````lean$/{f=1;next} /^````$/{f=0} f' > formalization/candidates/HeatLayer.lean.txt`
  and check the sha256 above.
- **Heat layer approved (A-008, Sky Cao: "Ok, I approve of all the statements") and frozen** under
  `Frozen/Heat/`: 11 SEALED definition anchors (re-exported by the root) and 4 `DRAFT_SORRY` ∃!
  anchors with empty quarantined providers under `Proofs/Heat/` (never import them elsewhere).
  Reduction OK (byte-identical to `7b749540…5243`); CHECK-ALL OK; details in `PROGRESS.md`.
- A-008 trace: [PR #25 comment by `skycao`](https://github.com/skycao/SYMH_global_Lean/pull/25#issuecomment-6931672877);
  PR #25 merged (closes #22), branch deleted.
- **Proofs deferred (Sky Cao, 2026-11-16):** asked "Can I defer these proofs until after the main
  theorems are stated?", then "Yes, please record this." The proofs of all six `DRAFT_SORRY`
  ∃! theorems (layer 4b and heat layer) wait until `thm:global_soft` and `thm:global_hard` are
  frozen; statements come first (recorded in `ROADMAP.md`, "State"). Later statements use only
  the sealed predicates. Safeguard: before freezing a layer that leans on the propagators (item
  7, the ℐ_T norm), have a fresh agent re-check the propagator uniqueness argument (heat-layer
  audit §2b), since a false ∃! would force new versions of every statement built on its predicate.
- **Next (statements first):** the rest of stream A's statements: the YM flow from rough data
  (item 5), the covariant Hölder norms (item 7), the initial class ℐ_T (item 8) — in progress,
  see "RESUME HERE"; then streams B–E toward the two theorem statements (`ROADMAP.md`).
- **Superseded by the deferral above** (kept for later): (1) Plan the heat-layer proofs (audit F5: a hand-built parabolic theory; proof routes in
  `audits/2026-11-16-preapproval-heat-layer.md`), starting with a source-graph slice. (2) The ∃! proofs can be briefed to workers (needs: product
  𝒞^{1−κ} × 𝒞^{−κ} → 𝒞^{−κ} for κ < 1/2, ∂ : 𝒞^{1−κ} → 𝒞^{−κ}, (∂_j g) g⁻¹ ∈ range ι for
  smooth g, ρ Lipschitz on G for the Higgs case — see the layer-4b audit notes); first a source
  graph slice for them. (3) Next definition layer per `ROADMAP.md` / issue #11: heat
  propagators/kernels 𝔭_B, 𝔮_B (R-014 predicates + ∃!), then noise approximations.

## Session 6 (2026-11-14) — layer 4b drafted

- Branch `formalization/layer4b-gauge`, cut from `main` = `d5e827e`, pushed with one records
  commit (session-5 handover edits and session-6 layer-4b source notes and audit) and a
  draft PR carrying the exact candidate text. Nothing approved or frozen.
- Layer 4b candidate: `formalization/candidates/Layer4b.lean.txt` (git-ignored, UNAPPROVED),
  draft 2, sha256 `3e2c2b7fc0cef7a81297df3b4c352252f2995305a85b6edf280dfae187fc5a43`.
  `IsSmoothGaugeActionConn` (matrix-picture relation), `IsGaugeActionConn`,
  `IsGaugeActionHiggs` (rough actions as continuous extensions: limit along every smooth
  approximation), and ∃! statements `existsUnique_isGaugeActionConn`,
  `existsUnique_isGaugeActionHiggs` (R-014). Design and rationale (Ad as a map deferred):
  `source-notes/layer4-gauge.md`, "Layer 4b draft".
- **Moving machines (Sky Cao continues on the work machine, 2026-11-16):** the branch is pushed
  and has a draft PR whose description holds the exact candidate. On the new machine, from
  the repo root: `git fetch origin && git switch formalization/layer4b-gauge`, then
  `mkdir -p formalization/candidates && gh pr view formalization/layer4b-gauge --json body --jq .body | awk '/^````lean$/{f=1;next} /^````$/{f=0} f' > formalization/candidates/Layer4b.lean.txt`
  and `shasum -a 256 formalization/candidates/Layer4b.lean.txt` must print `3e2c2b7f…5a43`
  (full hash above). Do not show or approve a file whose hash differs. Machine notes below
  are for the home machine; the work machine is the 16-core/64 GB one in `AGENTS.md`.
- Audit recorded in `audits/2026-11-14-preapproval-layer4b.md` (draft 1 notes applied; draft 2
  re-audit all PASS). Next: walk Sky Cao through the exact text and ask for approval (A-007).
  The candidate is git-ignored: when asking for approval, post its exact text in the GitHub
  issue/PR so it can be recovered (as for layers 3 and 4a). On approval, freeze:
  three definition anchors under `Frozen/Gauge/`, two theorem anchors as DRAFT_SORRY
  (frozen statement + registered provider, as for the pilot anchors).

- Parallel-work roadmap for collaborators: [issue #11](https://github.com/skycao/SYMH_global_Lean/issues/11)
  (posted 2026-11-15 as `skycao` at Sky Cao's request). Streams: A linear covariant heat
  theory (items 6, 10 → 7, 8, global covariant norms; critical path), B 𝖤 and T^{(1)}, T^{(2)},
  C 𝒫/ρ_ε/renormalisation constants/parameters, D invnorm (after 4b and ℐ_T), E noise
  approximations and SYMH-ε (after A and C). The same text is `formalization/ROADMAP.md`
  (merged to `main` in PR #12, `d5e827e`). When a collaborator asks for a task there,
  open a separate issue with a full brief (`CONTRIBUTING.md` §2).

## Session 5 (Codex orchestrator) — layer 4a

- **Ownership transfer:** Sky Cao: "For the next phase I will have claude be the orchestrator".
  Claude is the designated orchestrator for the next phase; the outgoing Codex session is
  handing over and will not continue orchestrator work in parallel.
- Session 5 started from clean `main` at `0d89be6` and used `formalization/layer4-gauge`.
  Posting the layer-4a approval issue/comment was explicitly authorized ("Yes, please go ahead")
  and completed as `skycao`. Subsequently Sky Cao requested "can you merge?", authorizing
  the commit, push, PR and merge. Commit `2190e60` landed in
  [PR #10](https://github.com/skycao/SYMH_global_Lean/pull/10), merge commit `8386976`.
  Local `main` was fast-forwarded to match `origin/main`; its tree equals the verified source
  commit. These handover updates to `HANDOFF.md` and `PROGRESS.md` are local, uncommitted
  documentation changes for Claude to carry forward; no new commit/push is implied by the
  ownership transfer. Authenticated account during the landing: `skycao`.
- Layer 4a candidate: `formalization/candidates/Layer4a.lean.txt` (git-ignored), sha256
  `6c38d6ab7135f145220eee49334fa6c240fc050e5068ad4cbcdba0c49fb58f4e`.
  Five definitions: `holderNormLtOne`, `littleHolderSpaceLtOne`, `gaugeMatrix`, `IsSmoothGauge`,
  `IsHolderGauge`. Norm/space cover 0 < α < 1; gauge predicate covers 1/2 < α < 1.
  The α = 1 endpoint, Ad, and rough action are deferred. This is only part of layer 4,
  not a completed gauge action. Independent audit of the original names: PASS WITH NOTES,
  no blocking findings (`audits/2026-11-13-preapproval-layer4a.md`). On 2026-11-14 Sky Cao
  requested the renaming from `posHolderNorm` / `posHolderSpace`; a mechanical comparison
  verified only those identifier substitutions. Renamed candidate re-elaborated. On
  2026-11-14, after the walkthrough, Sky Cao said "Ok, I approve". A-006 completed with
  [issue #9 and the approval comment](https://github.com/skycao/SYMH_global_Lean/issues/9#issuecomment-6878581154)
  posted as `skycao`; posted candidate verified byte-for-byte. Five whole-file SEALED
  definition anchors now live in `Frozen/Analysis/` (`HolderNormLtOne`, `LittleHolderSpaceLtOne`)
  and `Frozen/Gauge/` (`GaugeMatrix`, `IsSmoothGauge`, `IsHolderGauge`), re-exported by the root.
  Declaration-block reduction reproduces the approved hash; ABI hashes computed twice and
  identical; manifest updated. Targeted builds and source graph gate passed.
  `scripts/check_all.sh` → CHECK-ALL OK (all markers, 49 per-module replays).
  `scripts/kernel_replay.sh --full` → KERNEL-REPLAY OK (one fresh root replay, covering all
  50 project modules). Verification and merge complete; no layer-4a landing work remains.
  Recovery on a fresh machine: issue #9's body contains the exact candidate inside its
  four-backtick Lean code fence. Extract only that block, preserving its final newline,
  to `formalization/candidates/Layer4a.lean.txt`, then verify the full sha256 above.
  The UNAPPROVED banner is part of the approved candidate bytes; do not rewrite it.
  Source notes and proposed remaining split: `source-notes/layer4-gauge.md`.

- `main` (after PRs #5, #6, #7): layers 1 and 2 frozen (25 definition anchors); collaborator docs
  `ONBOARDING.md` and `CONTRIBUTING.md`; HARD RULE 7 amended (R-016); approvers are the paper's
  four authors through their GitHub accounts (R-017, procedure in `CONTRIBUTING.md` §1.1).
- **Layer 3 (pathwise noise) — approved (A-005) and frozen** as 3 whole-file `SEALED`
  definition anchors under `mathlib_project/YangMillsGlobal/Frozen/Noise/` (`noiseSpace_v1`,
  `isCylindricalWiener_v1`, `shiftNoise_v1`), re-exported by the root; `check_all.sh` and
  `kernel_replay.sh --full` OK (details in `PROGRESS.md`, session 4). Design
  decisions D1, D2′, D3–D6 are ruling R-018. Candidate (git-ignored, so it is not in the
  repo): `formalization/candidates/Layer3.lean.txt`, sha256
  `927d1ea2ec6ac3c343bfde35b01126be81346575d28339fd40d4adeec65dffec`.
  Its exact text is in the description of **PR #8** (`formalization/layer3-noise`, merged). On a
  fresh machine, from the repo root:
  `mkdir -p formalization/candidates && gh pr view 8 --json body --jq .body | awk '/^````lean$/{f=1;next} /^````$/{f=0} f' > formalization/candidates/Layer3.lean.txt`
  then `shasum -a 256 formalization/candidates/Layer3.lean.txt` must print the hash above
  (verified to round-trip on 2026-11-13). Do not show or approve a file whose hash differs.
  Declarations: `NoiseSpace` (𝒴 = 𝔤² ⊕ V, `WithLp 2` product), `IsCylindricalWiener 𝓕 P W`
  (fields `isDistribution` locally uniform in t, `zero`, `continuous`, `adapted`, `gaussian`,
  `indep`), `shiftNoise`. Audit + re-audit: no blocking findings
  (`audits/2026-11-13-preapproval-layer3.md`).
- **Next steps:**
  1. Done: approval A-005 ([trace](https://github.com/skycao/SYMH_global_Lean/pull/8#issuecomment-6870665245)
     by `skycao`), freeze, commit `bdf1203`, and merge PR #8 (`0d89be6`).
  2. Freeze recipe lesson: `#min_imports in` misses instances found by type-class search (here
     `MeasureSpace Torus2`, which needs `MeasureTheory.Integral.IntervalIntegral.Periodic`); build
     each frozen module before computing hashes. `open` lines naming namespaces absent from the
     narrowed imports must be dropped per file.
  3. Layer 4a is merged (PR #10); Claude starts the remaining gauge layer. Derive conjugation
     invariance of `LinearMap.range S.ι` from `mem_range_ι`, then draft Ad and its intended
     API; continue with the smooth and rough gauge actions. The scratch conjugation-range
     proof route is in `source-notes/layer4-gauge.md`; do not add range invariance as a new
     setting hypothesis. New source-facing definitions still need independent audit and
     exact-text approval. Endpoint α=1 remains deferred. After the gauge layer: heat
     propagators/kernels 𝔭_B, 𝔮_B (R-014 predicates + ∃!), then noise approximations.
- **Notes for the theorem layer (from the layer-3 audit):** right-continuity of 𝓕 enters as a
  theorem hypothesis (`[𝓕.IsRightContinuous]`, D2′); the strong Markov theorem needs conditioning
  on τ < ∞ (or τ < ∞ a.s.; in the paper t_m ≤ m), a lemma that τ + t is a stopping time over
  `ℝ≥0` (Mathlib's versions need `AddGroup` or `Countable`), and the shifted filtration;
  completeness of 𝓕 is still open (decide when freezing the theorems; first visible at L18582).
- Working style for Sky Cao: answers in prose; likes line-by-line explanations of Lean syntax;
  commit/push/PR only with go-ahead.
- Machine notes: Sky Cao clarified on 2026-11-14 that the current home machine is a 2017 Mac
  with 16 GB RAM; it differs from the office machine. Expect longer verification times here;
  office-machine estimates do not apply. `gh` and Python 3.12 are installed via Homebrew (built
  from source); run gates with `/usr/local/opt/python@3.12/libexec/bin` and `~/.elan/bin` first
  on `PATH` (system `python3` is 3.9).

## Session 3 (2026-11-13): layer 1 approved (A-003) and frozen

- The author approved the exact layer-1 candidate (sha256 `3839a14d…c25b`), keeping the R-012
  matrix encoding after discussing Mathlib's Lie group API (see A-003 for why it is not used).
  Nine whole-file `SEALED` definition anchors now live in `mathlib_project/YangMillsGlobal/Frozen/Setting/`
  (`Torus2` + companion instance `fact_two_pi_pos`, `torusProj`, `torusPartial`, `YMHSetting`,
  `OneFormVal`, `covD`, `curvature`, `covDivCurvature`, `IsYMFlowOn`), re-exported by the root.
- **Freeze recipe for definition layers** (reuse for layer 2+): one module per declaration;
  header = comment line, `module`, `public import`s from `#min_imports in <decl>` in a scratch
  copy (plus whatever a shared `variable` line needs, e.g. `FiniteDimensional.Defs`), module
  docstring, `@[expose] public section`, `namespace YangMillsGlobal`; then the candidate's blocks
  verbatim (repeat the shared `variable` block in each file that needs it). Verify with a scratch
  block-reduction check against the candidate hash; manifest entry with transitive
  `definition_closure`, ABI via `python3 scripts/abi_hash.py` (twice), `full_file_sha256`.
- Guard patched (definition anchors may be `def`/`abbrev`/`structure`; optional
  `companion_instances`); mutation suite `GUARD-TESTS OK (31 cases)`. `check_all.sh` and
  `kernel_replay.sh --full` OK.
- Layer 1 landed as commit `8eab5f1`, PR #5 (`formalization/section2-design` → `main`).
- **Layer 2 approved (A-004) and frozen** (16 definition anchors: distributions as finite-order
  functionals on smooth test functions, Fourier heat flow, 𝒞^α_x for α < 0 via the heat-flow
  norm with an ∞-guard, C⁰_t / right limits / uniform convergence / pointwise L^∞_loc, two-form
  norm). Audit: `audits/2026-11-13-preapproval-layer2.md`. Committed and pushed on the same
  branch (PR #5) with the author's go-ahead.
- **Constraints for later layers:** every statement keeps `0 < κ` (for α ≥ 0 the Layer-2
  predicates are degenerate); unfold `negHolderNorm` through lemmas; 𝒢_{1−κ} needs its own
  positive-regularity Hölder definition; E-valued test functions (for the R-015 noise) get a
  derived pairing ũ(φ) = Σ_a ⟨u(φ_a), e_a⟩, no re-freeze.
- **Next:** layer 3, the pathwise noise (R-015; step 4 of the session-2 list below), then the
  gauge-group layer (𝒢_{1−κ}, Ad, gauge action) and heat propagators (R-014).
- Manifest-entry recipe (layer 2): generate entries with a scratch script computing the
  transitive closure from `public import YangMillsGlobal.Frozen.*` lines, print compactly, paste
  with Edit; then the guard.
- Usability notes for later layers: `covD` on V-valued maps is
  `covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar)`; `curvature`/`torusPartial` give junk 0
  off differentiability (never apply to C^{−κ} data).

## Where we are

**Phase 0 (pilot) is complete and merged into `main`.** Both pilot anchors are
`PROVED` (two-key: independent seal audit PASS + full fresh `leanchecker` replay OK),
with 0 excess hypotheses and axioms `propext`, `Classical.choice`, `Quot.sound` only.
Both are re-exported from the root module `YangMillsGlobal`.

| Anchor (manifest id) | Source | PR | Status |
|---|---|---|---|
| `YangMillsGlobal.gronwall` (`gronwall_v1`) | `lemma:gronwall`, L3551–3561 | #1 | PROVED |
| `YangMillsGlobal.supermartingale_Z_bound` (`supermartingale_Z_bound_v1`) | `prelim:lem-Z-supermartingale-bound`, L3668–3678 | #2 (freeze), #3 (proof) | PROVED |

- Source graph (`formalization/DEPGRAPH.md`): 24 nodes, roots = both anchors,
  slice + global reviews PASS, gate `formalization/tools/lint_graph.sh --reviewed --check` OK.
- Author rulings in force: R-001 (`condLExp` default for E[X|G], X ≥ 0), R-002
  (pilot anchors not split), R-003 (K real), R-004 (keep p > 3/2), R-005 (Step 1
  closed by the formalization), R-006 (Gronwall: T any real; L^∞ = ess sup), plus
  statement approvals A-001, A-002. No open author questions.
- Reusable Lean infrastructure (`mathlib_project/YangMillsGlobal/`):
  - `Probability/CondLExp.lean`: tower `condLExp_condLExp_of_le`, pull-out
    `condLExp_mul_of_measurable_left`.
  - `Probability/CondLExpJensen.lean`: `condLExp_comp_le_of_eq_iInf_affine`.
  - `Probability/CondLExpRpow.lean`: `rpow_eq_iInf_affine`, `condLExp_rpow_le`.
  - `Probability/CondLExpIter.lean`: `condLExp_le_of_condLExp_succ_le`.
  - `Analysis/RunningEssSup.lean`, `Analysis/IntegralGronwall.lean`.
  - `Prelim/ZLemma/*`: `zAbove` (+ `mem_zAbove_iff`, `measurableSet_zAbove`), Step 1
    `zLemma_exists_R_A`, `zH` lemmas, `zLemma_single_excursion` (Step 3, generic start
    time j), `zLemma_excursion_from_below` (Step 4), `zLemma_step5`.

## Session 2 (2026-11-11): Phase 2 on the §2.3 global theorems — READ THIS FIRST

**Goal (R-007):** freeze exact Lean statements of `thm:global_soft` (L1940–1954) and
`thm:global_hard` (L2229–2249), after building their definitional closure layer by layer
(17 layers, table in `formalization/PHASE2-DESIGN.md`). The decay-mechanism proposition and
the §3.5 propositions (former Phase 1, below) are deferred. Branch
`formalization/section2-design` (pushed to origin; no PR yet — open one once layer 1 is
frozen). Nothing is frozen.

**Author rulings made this session** (all in `RULINGS.md`):

| Id | Content |
|---|---|
| R-007 | Phase 2 scope: only the two global theorems |
| R-008 | Item (i): the limit exists **for every** ρ ∈ 𝒫 (ρ-independence not claimed); on (t_m, t_{m+1}] start from the right limit (A(t_m+), Φ(t_m+)), background = YM flow from A(t_m+), noise shifted by t_m; convergence **a.s.** |
| R-009 | Theorems hold on any probability space |
| R-010 | Parameters: "for all sufficiently small values, nested in the source's order, as indicated in Section 3" (L2491–2526) |
| R-011 | Expectations = `∫⁻`, with a.e.-measurability asserted in the conclusion |
| R-012 | G = closed connected subgroup of O(n) |
| R-013 | 𝕋² is its own type `Fin 2 → AddCircle (2π)`; derivatives/smoothness through the covering map; proofs may pass to periodic functions on ℝ² |
| R-014 | Objects defined as "the unique solution" (𝔭_B, 𝔮_B, heat propagators, SYMH-ε solutions) enter statements through literal predicates, each paired with a frozen ∃! theorem; implicit existence claims are stated explicitly |
| R-015 | Noise is **pathwise**: a 𝒴-valued (𝒴 = 𝔤² ⊕ V) cylindrical Wiener process W(ω, t) in periodic distributions on 𝕋², ξ = ∂_t W; pathwise shifts at stopping times; pathwise integration (by parts in time) of C¹/BV-in-time, smooth-in-space kernels, including random 𝓕_{t_m}-measurable ones |

**Layer 1 candidate — APPROVED and FROZEN on 2026-11-13 (A-003; see Session 3). Steps 1–2 below are done.**
`formalization/candidates/Layer1.lean.txt` (git-ignored; sha256
`3839a14dafe6866cd097a7eded8806a18d4ecc5b828fd7679e933030c8aec25b`). Declarations:
`fact_two_pi_pos`, `Torus2`, `torusProj`, `torusPartial`, `YMHSetting` (Setting 1.1 under
R-012: G, ι, `mem_range_ι`, bracket, `inner_Ad`, ρ, ρStar, mass), `OneFormVal` (ℓ² one-form
values), `covD`, `curvature`, `covDivCurvature`, `IsYMFlowOn`. Elaborates with
`nice -n 5 lake env lean`. Independent pre-approval audit: draft 1 + re-audit of draft 2,
all PASS / PASS-WITH-NOTES (`formalization/audits/2026-11-11-preapproval-layer1.md`).
The full text was shown to the author, who walked through `Torus2`, `torusPartial`, the
G/ι/`mem_range_ι`/bracket/`inner_Ad` fields and `NormedSpace.exp` (a topological-ring
definition, no norm needed; it is the matrix exponential on `Matrix (Fin n) (Fin n) ℝ`).
**The author has not yet approved it.** Remaining fields not yet discussed: `ρ`,
`continuous_ρ`, `ρStar`/`ρ_exp`, `mass*`, `OneFormVal`, `covD`, `curvature`,
`covDivCurvature`, `IsYMFlowOn`.

**Next steps (in order):**
1. Resume the walkthrough if the author wants, then ask for approval of the exact text
   (sha256 above), including the R-012 encoding of 𝔤/ρ/ρ_* (audit finding 9).
2. On approval: record approval A-003 in `RULINGS.md`; freeze mechanically — one frozen
   module per declaration under `YangMillsGlobal/Frozen/Setting/…` (`module` header, narrowed
   `public import`s instead of `import Mathlib`, `public section`, `@[expose]` on defs), one
   manifest entry each (`kind: "definition"`, `SEALED`, `full_file_sha256`); check that the
   declaration bytes reduce to the approved candidate; run `scripts/check_all.sh`.
   Decide with the author whether `fact_two_pi_pos` (an instance) is frozen with `Torus2`.
3. Draft layer 2: periodic distributions on 𝕋² (proposal: E-valued distributions =
   linear functionals on smooth test functions 𝕋² → E of finite order, bounded by a C^k norm);
   C^α_x as the closure of smooth functions in an equivalent Besov–Hölder norm (only used
   qualitatively, Remark L1816; e.g. heat-semigroup characterization for α < 0);
   C⁰_t C^{−κ}_x and right limits; the two-form norm ½ Σ |Q_ij|² (L2606, audit residual).
4. Layer 3: the pathwise noise (R-015): cylindrical Wiener process w.r.t. a `Filtration NNReal`
   (W(0) = 0, t ↦ W(t)(φ) continuous, Gaussian increments with variance (t−s)‖φ‖²_{L²},
   increments independent of 𝓕_s jointly over φ, linear in φ); `Measurable` fields (audit
   finding 3); stopping times are `Ω → WithTop NNReal` in this Mathlib (finding 8).
5. Later layers: `Ad` as a map (prove range invariance), 𝐁 via `InnerProductSpace.toDual`,
   gauge action as a matrix-picture relation (finding 4), 𝒢_{1−κ}, heat kernels/propagators
   (R-014 predicates + ∃!), noise approximations, renormalisation constants, SYMH-ε, ℐ_T,
   `invnorm` (+ `lemma:invnorm-well-def`), 𝖤, T^{(1)}, T^{(2)}, global covariant Hölder norms;
   then draft the two theorems themselves.

**Author interaction notes:** the author prefers to answer in prose rather than through the
multiple-choice question tool (one such prompt was rejected), and appreciates line-by-line
explanations of Lean syntax.

## Former next step (Phase 1, deferred by R-007)

**Phase 1: the remaining §3.5 propositions.** For each: transcribe the source,
draft the exact Lean statement (transient file), get an independent pre-approval
audit, show the author the exact text, freeze on approval, extend the graph,
prove, seal, audit.

1. `prelim:prop-X-supermartingale` (statement L3630–3654, proof L3789–3837). Its
   proof applies the Z-lemma to Z = X + 2W with W_m = E[U_{m+1}^p | G_m]^{1/p},
   U_{m+1} = (Y_{m+1} − εD_m)_+. Conditional expectations under R-001 (`condLExp`).
   The conclusion has a sup and a limsup over m; constant C = C(ε,c,p,r,K).
   Expected new infrastructure: little beyond the existing `condLExp` layer
   (tower for W_{m+1}, Minkowski-type bound for E[(X+2W)^p|G]^{1/p}).
2. `prelim:prop-stopping-time` (statement L3843–3857, proof L3864–4016). Reuses the
   Z-lemma's proof internals (R, A, B; the excursion bounds for an arbitrary start
   time — `zLemma_single_excursion` already supports this), physical times
   t_m = Σ τ_{k+1}, M_T = inf{m ≥ 1 : t_m ≥ T}. Needs: optional stopping for
   nonnegative supermartingales at unbounded (a.s. finite) stopping times, a.s.
   finiteness of M_T, conditional Markov. Expect a new `condLExp` stopping-time layer.
   Watch items: "M_T is almost surely finite" is part of the conclusion; C′ depends
   on (ε,c,p,q₁,q₂,r,K); τ_{m+1} is G_{m+1}-measurable with 0 < τ ≤ 1.

Suggested split: one anchor per proposition (ask the author; R-002 covered only
the pilot). Draft both statements in one round so the author can approve together.

## Playbook (what worked in the pilot)

- **Statements**: write the exact candidate in a transient file (scratchpad or
  `mktemp -d`), elaborate with `nice -n 5 lake env lean <file>`, get a fresh Opus
  pre-approval audit (five-bin table), keep an UNAPPROVED review copy in
  `formalization/candidates/<Name>.lean.txt` (git-ignored) with its sha256, show the
  author the exact text, then generate the frozen file mechanically from the
  candidate bytes (add the 2 comment lines, the provider `import`, the proof markers)
  and verify the reverse reduction reproduces the audited hash. Include a module
  docstring in the candidate from the start (the Gronwall frozen file lacks one; its
  style-lint warning is accepted because its bytes are approved).
- **Formula fidelity check** (lesson from A-011, audit F1): binder notations `⨆ x, …`, `⨅ x, …`,
  `∑ i, …`, `∫ x, …` extend their body to the right (precedence 60: `+` and `*` are absorbed, `<`
  and `=` are not), so `a * ⨆ x, f x + b` means `a * ⨆ x, (f x + b)`. Every audit brief for a
  definition with such operators must ask for a probe proving, by `rfl`, that the definition
  equals the fully bracketed source formula, plus a concrete-value probe.
- **Manifest**: `prefix/suffix` hashes via the marker split; ABI via
  `python3 scripts/abi_hash.py <Module> <Export>` (deterministic; run twice).
- **Graph**: orchestrator extracts; fresh Opus slice review (expect real catches —
  the Z slice failed 9/18 nodes on round 1); re-review by the same slice reviewer;
  then a different fresh Opus global review; set GLOBAL_REVIEWER/REF to the newest
  global review. Linter: `formalization/tools/lint_graph.sh [--write-dashboard|--check|--reviewed --check]`.
  `|` is the EDGE field separator — write E[X given G] in EDGE rationales.
- **Proofs**: the orchestrator fixes every helper's exact statement and elaborates
  it before briefing; workers own one new file each; paper-specific multi-step
  proofs are split into conditional helpers whose hypotheses are literally the
  previous steps' conclusions, discharged in the provider. Shared definitions go in
  an orchestrator-owned module (e.g. `Prelim/ZLemma/Defs.lean`) — watch for duplicate
  helper names across workers (prefix aux lemmas per file, e.g. `zLemma_step3_`).
  Verify every worker result yourself: build, exact-type `example`, `#print axioms`.
- **Seal**: a theorem with binders before the colon is sealed by
  `by exact <Provider> <all explicit binder names in order>` (the vendored guard
  accepts exactly this form or a bare `by exact <Provider>`). Add the sealed anchor to
  `YangMillsGlobal.lean` FIRST (guard rule 1, R-019), then `scripts/check_all.sh` (its kernel
  replay is one `--fresh` replay of the root closure plus per-module replays outside it,
  ~5 min; it refuses to run on a stale build), ABI recheck, fresh Opus seal audit; only then
  `PROVED`.
- **Models**: Sonnet for searches, routine helpers, assembly; Opus for statement
  audits, graph reviews, hard analysis/probability helpers. At most 2 concurrent
  Lean-building workers.
- **Permissions / tool use** (author preference): `.claude/settings.local.json`
  allowlists the exact forms `nice -n 5 lake build|env lean|env leanchecker …`,
  `python3 scripts/<checker>.py …`, `scripts/check_all.sh`, `scripts/kernel_replay.sh …`,
  `formalization/tools/lint_graph.sh …`. Use the Edit/Write tools for all file changes
  (no `python3` heredocs, no `sed -i`), keep shell commands simple, and brief workers
  the same way.
- **Git**: never commit on `main`; one branch + PR per unit of work; commit/push/PR
  only with the author's go-ahead; stage explicit paths and inspect the staged diff.
- **Lean MCP and the `lean4` plugin** (author instruction, 2026-11-17): the `lean-lsp`
  MCP server (`lean_goal`, `lean_multi_attempt`, `lean_diagnostic_messages`,
  `lean_local_search`, `lean_hover_info`, `lean_run_code`, `lean_verify`, the Mathlib
  search tools) may be used by any role as a fast read-only aid; `lean_build` is
  disabled in the server config. `lean_verify` is a pre-check only — the axiom audit of
  record is `scripts/check_all.sh`. The `lean4` plugin (cameronfreer/lean4-skills) does
  not know the frozen-anchor workflow: AGENTS.md overrides it. Do not use its
  committing skills (`lean4:checkpoint`), its autonomous multi-file provers/refactorers
  (`lean4:autoprove`, `lean4:autoformalize`, `lean4:refactor`, `lean4:sorry-filler-deep`,
  `lean4:axiom-eliminator`) or let any of its agents edit files beyond a brief's named
  files, run builds outside the HARD RULES forms, or commit. Any plugin agent used as a
  worker gets the HARD RULES verbatim like every other worker.

## Housekeeping

- Lake tracks content hashes, not mtimes (touching a file does not force a rebuild).
- `leanchecker` on the root module name in prefix mode segfaults (rc 139); the
  replay script handles this.
- Prompt-cache cost: start a fresh session per phase (this hand-off is designed for
  that) or `/compact` before long pauses.
