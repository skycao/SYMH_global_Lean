# Proof-source coverage manifest — Yang-Mills_Global.tex (global existence and moment bounds)

CORPUS: Yang-Mills_Global.tex @ git 54eeb35, sha256 ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c

This inventory covers the proofs of both global theorems and the two pilot roots.
It records the direct prerequisites in §§3–11, the shared formulations in §2,
and the reasons for excluding source material the root proofs do not use.

## Inventory

ITEM: inv:lemma:gronwall
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:gronwall@L3551-L3561
DISPOSITION: NODE lemma:gronwall
REASON: frozen root anchor gronwall_v1; statement transcribed into the source-statement fields
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-1 (audits/2026-11-10-topology-slice-gronwall.md)

ITEM: inv:lemma:gronwall#proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:gronwall@L3561-L3565
DISPOSITION: NODE lemma:gronwall#omitted-proof
REASON: no proof environment follows the lemma (next text, L3565, begins the temporal-regularity definitions); the absent argument is exposed as a SOURCE_GAP step
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-1 (audits/2026-11-10-topology-slice-gronwall.md)

ITEM: inv:prelim:lem-Z-supermartingale-bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3668-L3678
DISPOSITION: NODE prelim:lem-Z-supermartingale-bound
REASON: frozen root anchor supermartingale_Z_bound_v1; statement incl. displays prelim:eq-Z-assumption (premise) and prelim:eq-Z-conclusion (conclusion)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:prelim:eq-Z-assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-Z-assumption@L3670-L3672
DISPOSITION: NODE prelim:lem-Z-supermartingale-bound
REASON: a premise of the root statement, recorded in its SOURCE_HYPOTHESES (not a separate node)
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:prelim:eq-Z-conclusion
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-Z-conclusion@L3674-L3676
DISPOSITION: NODE prelim:lem-Z-supermartingale-bound
REASON: the root's conclusion, recorded in its SOURCE_CONCLUSION
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:Z-proof-step1
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3683-L3689
DISPOSITION: NODE prelim:lem-Z-supermartingale-bound#step1-asymptotics, prelim:eq-Z-bound-large-values, prelim:eq-Z-bound-small-values
REASON: Step 1: asserted choice of R, A (SOURCE_GAP) and the two labelled consequences
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:Z-proof-step2
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3691-L3737
DISPOSITION: NODE prelim:lem-Z-supermartingale-bound#step2-H-properties, prelim:lem-Z-supermartingale-bound#step2-concavity-inequality, prelim:eq-supermartingale, prelim:eq-supermartingale-simpler, ext:conditional-jensen, ext:conditional-holder, ext:cond-exp-pull-out, ext:discrete-hitting-time, ext:cond-exp-add
REASON: Step 2: H_m properties, concavity bound, the two stopped supermartingales; uncited Jensen/Hölder/pull-out/hitting-time/additivity as externals
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:prelim:eq-supermartingale-first-second
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-supermartingale-first@L3704-L3708
DISPOSITION: NODE prelim:eq-supermartingale
REASON: labels prelim:eq-supermartingale-first and prelim:eq-supermartingale-second: decomposition displays inside the proof of prelim:eq-supermartingale; routine split, not separate obligations
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:prelim:eq-supermartingale-simpler-decomposition
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-supermartingale-simpler-decomposition@L3728-L3732
DISPOSITION: NODE prelim:eq-supermartingale-simpler
REASON: decomposition display inside the proof of prelim:eq-supermartingale-simpler
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:Z-proof-step3
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3739-L3760
DISPOSITION: NODE prelim:eq-single-excursion, prelim:eq-supermartingale-application, prelim:lem-Z-supermartingale-bound#step3-H-lower-bound, ext:cond-exp-tower, ext:cond-exp-mono
REASON: Step 3: single excursion above R; iterated H-bound; H lower bound; tower property and monotonicity
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:Z-proof-step4
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3762-L3775
DISPOSITION: NODE prelim:eq-excursion-starting-below, prelim:lem-Z-supermartingale-bound#step4-time-shifted-excursion
REASON: Step 4: time-shifted application of Step 3 and conditioning on G_k
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:Z-proof-step5
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3777-L3787
DISPOSITION: NODE prelim:lem-Z-supermartingale-bound#step5-conclusion, prelim:lem-Z-supermartingale-bound#step5-series-bound
REASON: Step 5: last-visit decomposition and summation
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:Z-footnote-nu
KIND: heading
SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3695-L3695
DISPOSITION: EXCLUDED
REASON: footnote explaining the choice of the symbol nu; notation only
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:Z-remark-bounded-initial
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:supermartingale@L3656-L3658
DISPOSITION: EXCLUDED
REASON: qualitative reduction to bounded X_0, Y_0 (and Z_0) when conditioning on G_0; made unnecessary by the generalized conditional expectation of R-001; the choice not to model it is recorded in CONVENTIONS
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:prelim:rem-martingale-global-iteration
KIND: heading
SOURCE: Yang-Mills_Global.tex#prelim:rem-martingale-global-iteration@L3660-L3666
DISPOSITION: EXCLUDED
REASON: remark about Proposition prelim:prop-X-supermartingale and the global iteration, plus a transition sentence; not used in the Z-lemma proof
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:Z-section-intro
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:supermartingale@L3626-L3628
DISPOSITION: EXCLUDED
REASON: motivation; the citations PR99/DFMS04 are credited as the basis of the argument, but the proof at L3680-3787 invokes no cited result
COVERAGE_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)

ITEM: inv:thm:global_soft
KIND: theorem
SOURCE: Yang-Mills_Global.tex#thm:global_soft@L1940-L1954
DISPOSITION: NODE thm:global_soft
REASON: Soft statement with the approved R-027/R-029 quantifiers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:thm:global_hard
KIND: theorem
SOURCE: Yang-Mills_Global.tex#thm:global_hard@L2229-L2249
DISPOSITION: NODE thm:global_hard
REASON: Hard statement with the approved R-027/R-031 quantifiers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:soft-stopping-and-path
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#thm:global_soft@L1941-L1941
DISPOSITION: NODE thm:global_hard#nonaccumulation, thm:global_hard#measurable-glue
REASON: Shared construction establishes soft existence, path bounds and stopping times.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:main:item-soft-SYMH
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:item-soft-SYMH@L1943-L1943
DISPOSITION: NODE thm:global_hard#interval-limit
REASON: Shared stopped-interval convergence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:main:item-soft-initial
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:item-soft-initial@L1944-L1944
DISPOSITION: NODE thm:global_hard#restart, thm:global_hard#measurable-glue
REASON: The chosen next datum and its identification with the actual pasted right limit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:item:thm:global_soft_unif_in_time
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#item:thm:global_soft_unif_in_time@L1945-L1952
DISPOSITION: NODE thm:global_soft#deterministic-moments
REASON: Unconditional deterministic-time moments and limsup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:hard-stopping-and-path
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#thm:global_hard@L2230-L2230
DISPOSITION: NODE thm:global_hard#nonaccumulation, thm:global_hard#measurable-glue, thm:global_hard#split
REASON: Hard stopping and local negative-Hölder requirements.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:main:item-global-SYMH
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:item-global-SYMH@L2232-L2232
DISPOSITION: NODE thm:global_hard#interval-limit
REASON: The common interval proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:main:item-global-initial
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:item-global-initial@L2233-L2233
DISPOSITION: NODE thm:global_hard#restart, thm:global_hard#measurable-glue
REASON: The chosen next datum and its identification with the actual pasted right limit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:main:item-global-decomposition
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:item-global-decomposition@L2234-L2234
DISPOSITION: NODE thm:global_hard#split
REASON: Endpoint equality of the stopped decomposition and representatives.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:main:item-global-smooth-part
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:item-global-smooth-part@L2235-L2242
DISPOSITION: NODE thm:global_hard#smooth-moments
REASON: The two smooth moment displays and their data scopes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:main:item-global-rough-part
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:item-global-rough-part@L2243-L2247
DISPOSITION: NODE thm:global_hard#rough-moments
REASON: The two rough part suprema and the same-background norm definitions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:global-initial-split
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15352-L15357
DISPOSITION: NODE thm:global_hard#initial-split
REASON: The initial split borrowed at L15367, independent of the later deterministic-time proposition proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:joint-global-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#thm:global_hard@L15366-L15370
DISPOSITION: NODE thm:global_hard#restart, thm:global_hard#interval-limit, thm:global_hard#nonaccumulation, thm:global_hard#measurable-glue, thm:global_hard#split, thm:global_hard#smooth-moments, thm:global_hard#rough-moments, thm:global_soft#deterministic-moments
REASON: The common global proof followed by the hard and soft quantitative clauses and the necessary omitted assembly steps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:global-flat-initial-norm
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15353-L15357
DISPOSITION: NODE thm:global_hard#flat-initial-norm
REASON: The displayed admissible scale uses the two finite flat-background norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:global-soft-gauge-measurability
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#thm:global_soft@L15369-L15369
DISPOSITION: NODE thm:global_soft#gauge-norm-measurability
REASON: Approved measurable gauge-invariant norm in the deterministic-time application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:global-reverse-fatou
KIND: external
SOURCE: Yang-Mills_Global.tex#thm:global_hard@L15367-L15369
DISPOSITION: NODE ext:reverse-fatou
REASON: Separate removal of conditional expectations in the limiting estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-root-emission
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:thm:global_hard#interval-limit#witness-transfer
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#thm:global_hard@L15367-L15367
DISPOSITION: NODE thm:global_hard#interval-limit#witness-transfer
REASON: The shared interval construction must satisfy the universal background and kernel quantifiers of the approved formulation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-integration
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prop:modified-iteration-uniform-bounds
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L14299-L14310
DISPOSITION: NODE prop:modified-iteration-uniform-bounds
REASON: Uniform conditional smooth-energy moments and finite crossing indices.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:prop:modified-iteration-uniform-bounds#history
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L15306-L15310
DISPOSITION: NODE prop:modified-iteration-uniform-bounds#history
REASON: Adapted variables and histories for the abstract inequalities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:prop:modified-iteration-uniform-bounds#decay
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L15306-L15310
DISPOSITION: NODE prop:modified-iteration-uniform-bounds#decay
REASON: Decay and positive excess at the noninitial iterations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:prop:modified-iteration-uniform-bounds#initial
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L15312-L15316
DISPOSITION: NODE prop:modified-iteration-uniform-bounds#initial
REASON: Initial excess moment and choice of the abstract initial scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:prop:modified-iteration-uniform-bounds#index-moments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L15318-L15326
DISPOSITION: NODE prop:modified-iteration-uniform-bounds#index-moments
REASON: Iteration-index moment supremum and limsup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:prop:modified-iteration-uniform-bounds#positive-adapted-increments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L15328-L15341
DISPOSITION: NODE prop:modified-iteration-uniform-bounds#positive-adapted-increments
REASON: Positive bounded and stopped-measurable whole increments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:prop:modified-iteration-uniform-bounds#inverse-increments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L15328-L15336
DISPOSITION: NODE prop:modified-iteration-uniform-bounds#inverse-increments
REASON: Previous-history conditional inverse-increment moments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:prop:modified-iteration-uniform-bounds#crossing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L15328-L15341
DISPOSITION: NODE prop:modified-iteration-uniform-bounds#crossing
REASON: Crossing-index moments at the successor of the first crossing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:prop:modified-iteration-uniform-bounds#commented-first-step
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L15322-L15325
DISPOSITION: EXCLUDED
REASON: Commented-out alternate calculation in the pinned TeX.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:prop:modified-iteration-uniform-bounds#commented-inverse-origin
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:modified-iteration-uniform-bounds@L15337-L15340
DISPOSITION: EXCLUDED
REASON: Commented-out alternate calculation in the pinned TeX.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-uniform-moments-emission
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:section:main-heat#setup
KIND: display
SOURCE: Yang-Mills_Global.tex#section:main-heat#setup@L1433-L1446
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:section:covariant-heat-kernel-estimates#setup
KIND: display
SOURCE: Yang-Mills_Global.tex#section:covariant-heat-kernel-estimates#setup@L4024-L4026
DISPOSITION: EXCLUDED
REASON: Section setup. The retained contracts carry the ambient smooth background and specify exactly where it must be a Yang–Mills flow.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:section:covariant-heat-kernel-estimates#yang-mills-flow
KIND: display
SOURCE: Yang-Mills_Global.tex#section:covariant-heat-kernel-estimates#yang-mills-flow@L4281-L4284
DISPOSITION: NODE section:covariant-heat-kernel-estimates#yang-mills-flow
REASON: Reviewed source unit for Yang mills flow.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:ext:linear-parabolic-evolution
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:linear-parabolic-evolution@L1454-L1463
DISPOSITION: NODE ext:linear-parabolic-evolution
REASON: Reviewed source unit for Time-dependent linear parabolic evolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:ext:scalar-torus-heat-kernel
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:scalar-torus-heat-kernel@L1515-L1515
DISPOSITION: NODE ext:scalar-torus-heat-kernel
REASON: Reviewed source unit for Scalar heat kernel normalization and estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:ext:scalar-heat-comparison
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:scalar-heat-comparison@L4299-L4302
DISPOSITION: NODE ext:scalar-heat-comparison
REASON: Reviewed source unit for Distributional scalar heat comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:ext:BC24-power-chain-rule
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:BC24-power-chain-rule@L4095-L4095
DISPOSITION: NODE ext:BC24-power-chain-rule
REASON: Reviewed source unit for BC24 covariant power energy computation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:ext:Ni2008-li-yau
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:Ni2008-li-yau@L4210-L4213
DISPOSITION: NODE ext:Ni2008-li-yau
REASON: Reviewed source unit for Ni2008 li yau.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:intro-covariant-heat-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:intro-covariant-heat-equation@L1440-L1446
DISPOSITION: NODE eq:intro-covariant-heat-equation
REASON: Source-labeled Intro covariant heat equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:intro-covariant-heat-equation-with-curvature
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:intro-covariant-heat-equation-with-curvature@L1440-L1450
DISPOSITION: NODE eq:intro-covariant-heat-equation-with-curvature
REASON: Source-labeled Intro covariant heat equation with curvature.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:kernel:def-kernels
KIND: definition
SOURCE: Yang-Mills_Global.tex#kernel:def-kernels@L1453-L1465
DISPOSITION: NODE kernel:def-kernels
REASON: Source-labeled Covariant heat kernel definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:intro-pB-characterization
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:intro-pB-characterization@L1454-L1458
DISPOSITION: NODE eq:intro-pB-characterization
REASON: Source-labeled P reproducing characterization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:intro-qB-characterization
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:intro-qB-characterization@L1459-L1463
DISPOSITION: NODE eq:intro-qB-characterization
REASON: Source-labeled Q reproducing characterization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:rem:geometric
KIND: display
SOURCE: Yang-Mills_Global.tex#rem:geometric@L1467-L1472
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:def:Fnorm
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:Fnorm@L1476-L1486
DISPOSITION: NODE def:Fnorm
REASON: Source-labeled Weighted forward curvature norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:main:thm-pointwise-kernel
KIND: theorem
SOURCE: Yang-Mills_Global.tex#main:thm-pointwise-kernel@L1490-L1500
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:remark:main-thm-ptwise-bds#basepoint-translation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#remark:main-thm-ptwise-bds#basepoint-translation@L1502-L1505
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:thm-pointwise-kernel#energy-identity
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-pointwise-kernel#energy-identity@L1511-L1514
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:thm-pointwise-kernel#backward-localization
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-pointwise-kernel#backward-localization@L1515-L1518
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:eq:intro-monotonicity-integrated
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:intro-monotonicity-integrated@L1519-L1525
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:thm-pointwise-kernel#homogeneous-smoothing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-pointwise-kernel#homogeneous-smoothing@L1526-L1539
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:eq:intro-integrated-heat-kernel-monotonicity-G
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:intro-integrated-heat-kernel-monotonicity-G@L1545-L1553
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:thm-pointwise-kernel#one-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-pointwise-kernel#one-derivative@L1554-L1559
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:thm-pointwise-kernel#higher-derivative-sketch
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-pointwise-kernel#higher-derivative-sketch@L1559-L1563
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-parametrix#size
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:prop-parametrix#size@L1568-L1572
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-parametrix
KIND: proposition
SOURCE: Yang-Mills_Global.tex#main:prop-parametrix@L1567-L1578
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-parametrix#remainder-evolution
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:prop-parametrix#remainder-evolution@L1580-L1584
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-parametrix#remove-cutoff
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:prop-parametrix#remove-cutoff@L1573-L1577
DISPOSITION: EXCLUDED
REASON: The introductory uncut parametrix claim has a cutoff-support gap at L1573–L1577. Root consumers use the detailed cutoff parametrix in §4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-parametrix#one-form-combination
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:prop-parametrix#one-form-combination@L1586-L1586
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-kernel-YM-connection
KIND: proposition
SOURCE: Yang-Mills_Global.tex#main:prop-kernel-YM-connection@L1588-L1600
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-kernel-YM-connection#model-pde
KIND: display
SOURCE: Yang-Mills_Global.tex#main:prop-kernel-YM-connection#model-pde@L1589-L1593
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-kernel-YM-connection#spectrum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:prop-kernel-YM-connection#spectrum@L1595-L1599
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-kernel-YM-connection#whole-plane-exact
KIND: display
SOURCE: Yang-Mills_Global.tex#main:prop-kernel-YM-connection#whole-plane-exact@L1602-L1603
DISPOSITION: EXCLUDED
REASON: L5479 and L5563 explicitly identify the stationary exact-model branch as optional for later arguments. The perturbation estimate uses its own hypotheses and the individual radial–angular identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:main:prop-kernel-YM-connection#nonperturbative-operator
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:prop-kernel-YM-connection#nonperturbative-operator@L1608-L1612
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:eq:covariant-heat-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covariant-heat-equation@L4026-L4031
DISPOSITION: NODE eq:covariant-heat-equation
REASON: Source-labeled Covariant heat equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:covariant-heat-equation-with-curvature
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covariant-heat-equation-with-curvature@L4026-L4035
DISPOSITION: NODE eq:covariant-heat-equation-with-curvature
REASON: Source-labeled Covariant heat equation with curvature.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:notation:gronwall-loss
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:gronwall-loss@L4061-L4067
DISPOSITION: NODE notation:gronwall-loss
REASON: Source-labeled Gronwall loss.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:monotonicity
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:monotonicity@L4071-L4089
DISPOSITION: NODE prop:monotonicity
REASON: Source-labeled Monotonicity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:covariant-monotonicity-square
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covariant-monotonicity-square@L4072-L4083
DISPOSITION: NODE eq:covariant-monotonicity-square
REASON: Source-labeled Covariant monotonicity square.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:monotonicity#power
KIND: display
SOURCE: Yang-Mills_Global.tex#prop:monotonicity#power@L4084-L4088
DISPOSITION: NODE prop:monotonicity#power
REASON: Reviewed source unit for Power.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:monotonicity#power-zero-set
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:monotonicity#power-zero-set@L4084-L4088
DISPOSITION: NODE prop:monotonicity#power-zero-set
REASON: Reviewed source unit for Power zero set.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:integrated-covariant-monotonicity-square
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:integrated-covariant-monotonicity-square@L4098-L4102
DISPOSITION: NODE eq:integrated-covariant-monotonicity-square
REASON: Source-labeled Integrated covariant monotonicity square.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:integrated-covariant-monotonicity-square-ibp
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:integrated-covariant-monotonicity-square-ibp@L4103-L4107
DISPOSITION: NODE eq:integrated-covariant-monotonicity-square-ibp
REASON: Source-labeled Integrated covariant monotonicity square ibp.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:monotonicity-formula-integrated-initial-bounds
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:monotonicity-formula-integrated-initial-bounds@L4112-L4127
DISPOSITION: EXCLUDED
REASON: The proof uses the individual equation or inequality recorded at its consumer. This record contains the encompassing lemma or remark.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:eq:integrated-heat-kernel-weighted-monotonicity
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:integrated-heat-kernel-weighted-monotonicity@L4112-L4121
DISPOSITION: NODE eq:integrated-heat-kernel-weighted-monotonicity
REASON: Source-labeled Integrated heat kernel weighted monotonicity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:integrated-time-and-heat-kernel-weighted-monotonicity
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:integrated-time-and-heat-kernel-weighted-monotonicity@L4122-L4127
DISPOSITION: NODE eq:integrated-time-and-heat-kernel-weighted-monotonicity
REASON: Source-labeled Integrated time and heat kernel weighted monotonicity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:monotonicity-formula-integrated-initial-bounds#absolute-forcing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:monotonicity-formula-integrated-initial-bounds#absolute-forcing@L4129-L4134
DISPOSITION: NODE lemma:monotonicity-formula-integrated-initial-bounds#absolute-forcing
REASON: Reviewed source unit for Absolute forcing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:e:equationphi
KIND: display
SOURCE: Yang-Mills_Global.tex#e:equationphi@L4143-L4147
DISPOSITION: NODE e:equationphi
REASON: Source-labeled Equationphi.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:higher-regularity-abstract#orthogonal-carrier
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-abstract#orthogonal-carrier@L4142-L4148
DISPOSITION: NODE lemma:higher-regularity-abstract#orthogonal-carrier
REASON: Reviewed source unit for Orthogonal carrier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:higher-regularity-abstract
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-abstract@L4142-L4180
DISPOSITION: EXCLUDED
REASON: The proof uses the individual equation or inequality recorded at its consumer. This record contains the encompassing lemma or remark.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:lemma:higher-regularity-abstract#forcing-norm
KIND: definition
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-abstract#forcing-norm@L4168-L4172
DISPOSITION: NODE lemma:higher-regularity-abstract#forcing-norm
REASON: Reviewed source unit for Forcing norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:higher-regularity-time-weighted-abstract-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:higher-regularity-time-weighted-abstract-intermediate@L4197-L4201
DISPOSITION: NODE eq:higher-regularity-time-weighted-abstract-intermediate
REASON: Source-labeled Higher regularity time weighted abstract intermediate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:higher-regularity-abstract#forcing-integration-by-parts
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-abstract#forcing-integration-by-parts@L4202-L4205
DISPOSITION: NODE lemma:higher-regularity-abstract#forcing-integration-by-parts
REASON: Reviewed source unit for Forcing integration by parts.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:higher-regularity-abstract#forcing-gradient-absorption
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-abstract#forcing-gradient-absorption@L4206-L4210
DISPOSITION: NODE lemma:higher-regularity-abstract#forcing-gradient-absorption
REASON: Reviewed source unit for Forcing gradient absorption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:higher-regularity-abstract#weight-gradient-absorption
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-abstract#weight-gradient-absorption@L4210-L4220
DISPOSITION: NODE lemma:higher-regularity-abstract#weight-gradient-absorption
REASON: Reviewed source unit for Weight gradient absorption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:higher-regularity-time-weighted-abstract
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:higher-regularity-time-weighted-abstract@L4160-L4172
DISPOSITION: NODE eq:higher-regularity-time-weighted-abstract
REASON: Source-labeled Higher regularity time weighted abstract.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:double-time-weighted-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:double-time-weighted-estimate@L4172-L4179
DISPOSITION: NODE eq:double-time-weighted-estimate
REASON: Source-labeled Double time weighted estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:higher-regularity-abstract#double-weight-derivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-abstract#double-weight-derivation@L4172-L4179
DISPOSITION: NODE lemma:higher-regularity-abstract#double-weight-derivation
REASON: Reviewed source unit for Double weight derivation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:higher-regularity-abstract-small-Lt1-Lxinfty
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-abstract-small-Lt1-Lxinfty@L4230-L4248
DISPOSITION: NODE lemma:higher-regularity-abstract-small-Lt1-Lxinfty
REASON: Source-labeled Higher regularity abstract small Lt1 Lxinfty.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:higher-regularity-abstract-small-Lt1-Lxinfty#energy-gronwall
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-abstract-small-Lt1-Lxinfty#energy-gronwall@L4250-L4256
DISPOSITION: NODE lemma:higher-regularity-abstract-small-Lt1-Lxinfty#energy-gronwall
REASON: Reviewed source unit for Energy gronwall.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:higher-regularity-abstract-alternative
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:higher-regularity-abstract-alternative@L4232-L4248
DISPOSITION: NODE eq:higher-regularity-abstract-alternative
REASON: Source-labeled Higher regularity abstract alternative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:heat-kernel-weighted-to-L-infty
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:heat-kernel-weighted-to-L-infty@L4263-L4269
DISPOSITION: NODE lemma:heat-kernel-weighted-to-L-infty
REASON: Source-labeled Heat kernel weighted to L infty.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:le:DF_bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:DF_bound@L4288-L4294
DISPOSITION: NODE le:DF_bound
REASON: Source-labeled Time-weighted first curvature derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:remark:curvature-pointwise-in-time-bound-Fnorm#monotone-lp
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#remark:curvature-pointwise-in-time-bound-Fnorm#monotone-lp@L4299-L4300
DISPOSITION: NODE remark:curvature-pointwise-in-time-bound-Fnorm#monotone-lp
REASON: Reviewed source unit for Monotone lp.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:curvature-pointwise-in-time-bound-Fnorm
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:curvature-pointwise-in-time-bound-Fnorm@L4299-L4304
DISPOSITION: NODE eq:curvature-pointwise-in-time-bound-Fnorm
REASON: Source-labeled Curvature pointwise in time bound Fnorm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:remark:curvature-pointwise-in-time-bound-Fnorm
KIND: display
SOURCE: Yang-Mills_Global.tex#remark:curvature-pointwise-in-time-bound-Fnorm@L4299-L4304
DISPOSITION: NODE remark:curvature-pointwise-in-time-bound-Fnorm
REASON: Source-labeled Curvature pointwise in time bound Fnorm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:remark:Fpert-less-time-weight
KIND: display
SOURCE: Yang-Mills_Global.tex#remark:Fpert-less-time-weight@L4306-L4326
DISPOSITION: NODE remark:Fpert-less-time-weight
REASON: Source-labeled Fpert less time weight.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:ptl-t-B-estimate-under-more-stringent-Fpert
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:ptl-t-B-estimate-under-more-stringent-Fpert@L4307-L4310
DISPOSITION: NODE eq:ptl-t-B-estimate-under-more-stringent-Fpert
REASON: Source-labeled Ptl t B estimate under more stringent Fpert.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:F-estimate-under-more-stringent-Fpert
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:F-estimate-under-more-stringent-Fpert@L4307-L4307
DISPOSITION: NODE eq:F-estimate-under-more-stringent-Fpert
REASON: Source-labeled F estimate under more stringent Fpert.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:remark:Fpert-less-time-weight#zeroth-l1-case-split
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#remark:Fpert-less-time-weight#zeroth-l1-case-split@L4317-L4324
DISPOSITION: NODE remark:Fpert-less-time-weight#zeroth-l1-case-split
REASON: Reviewed source unit for Zeroth l1 case split.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:Fpert-estimate-under-more-stringent-Fpert
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Fpert-estimate-under-more-stringent-Fpert@L4307-L4307
DISPOSITION: NODE eq:Fpert-estimate-under-more-stringent-Fpert
REASON: Source-labeled Fpert estimate under more stringent Fpert.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:subsection:covariant-heat-kernel-estimates#basepoint-translation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#subsection:covariant-heat-kernel-estimates#basepoint-translation@L4333-L4335
DISPOSITION: NODE subsection:covariant-heat-kernel-estimates#basepoint-translation
REASON: Reviewed source unit for Basepoint translation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:subsection:covariant-heat-kernel-estimates#terminal-weight-application
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#subsection:covariant-heat-kernel-estimates#terminal-weight-application@L4425-L4429
DISPOSITION: NODE subsection:covariant-heat-kernel-estimates#terminal-weight-application
REASON: Reviewed source unit for Terminal-Dirac eligibility for weighted estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-higher-regularity
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-higher-regularity@L4365-L4378
DISPOSITION: NODE prop:covariant-heat-equation-higher-regularity
REASON: Source-labeled Covariant heat equation higher regularity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:covariant-heat-equation-higher-regularity
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covariant-heat-equation-higher-regularity@L4370-L4377
DISPOSITION: NODE eq:covariant-heat-equation-higher-regularity
REASON: Source-labeled Covariant heat equation higher regularity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-higher-regularity#no-potential-product-carrier
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-higher-regularity#no-potential-product-carrier@L4365-L4377
DISPOSITION: NODE prop:covariant-heat-equation-higher-regularity#no-potential-product-carrier
REASON: Reviewed source unit for No potential product carrier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-higher-regularity#base-order
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-higher-regularity#base-order@L4380-L4384
DISPOSITION: NODE prop:covariant-heat-equation-higher-regularity#base-order
REASON: Reviewed source unit for Base order.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-higher-regularity#commuted-equation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-higher-regularity#commuted-equation@L4390-L4400
DISPOSITION: NODE prop:covariant-heat-equation-higher-regularity#commuted-equation
REASON: Reviewed source unit for Commuted equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-higher-regularity#weighted-step
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-higher-regularity#weighted-step@L4400-L4406
DISPOSITION: NODE prop:covariant-heat-equation-higher-regularity#weighted-step
REASON: Reviewed source unit for Weighted step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-higher-regularity#lower-remainder
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-higher-regularity#lower-remainder@L4411-L4417
DISPOSITION: NODE prop:covariant-heat-equation-higher-regularity#lower-remainder
REASON: Reviewed source unit for Lower remainder.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:pB-ptwise-bounds
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:pB-ptwise-bounds@L4339-L4346
DISPOSITION: NODE prop:pB-ptwise-bounds
REASON: Source-labeled Pointwise P kernel bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:zeroth-order-pB-ptwise-bd
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:zeroth-order-pB-ptwise-bd@L4339-L4342
DISPOSITION: NODE eq:zeroth-order-pB-ptwise-bd
REASON: Source-labeled Zeroth order p_B ptwise bd.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:pB-ptwise-bounds#sharp-comparison
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:pB-ptwise-bounds#sharp-comparison@L4339-L4342
DISPOSITION: NODE prop:pB-ptwise-bounds#sharp-comparison
REASON: Reviewed source unit for Sharp comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:pB-ptwise-bounds-p1
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#eq:pB-ptwise-bounds-p1@L4425-L4428
DISPOSITION: NODE eq:pB-ptwise-bounds-p1
REASON: Source-labeled P_B ptwise bounds p1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:subsection:covariant-heat-kernel-estimates#kernel-input-carrier
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#subsection:covariant-heat-kernel-estimates#kernel-input-carrier@L4425-L4425
DISPOSITION: NODE subsection:covariant-heat-kernel-estimates#kernel-input-carrier
REASON: Reviewed source unit for Kernel input carrier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:pB-ptwise-bounds#terminal-evaluation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:pB-ptwise-bounds#terminal-evaluation@L4429-L4433
DISPOSITION: NODE prop:pB-ptwise-bounds#terminal-evaluation
REASON: Reviewed source unit for Terminal evaluation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:pB-ptwise-bounds#midpoint-data
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:pB-ptwise-bounds#midpoint-data@L4434-L4440
DISPOSITION: NODE prop:pB-ptwise-bounds#midpoint-data
REASON: Reviewed source unit for Midpoint data.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:higher-order-pB-ptwise-bd
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:higher-order-pB-ptwise-bd@L4339-L4346
DISPOSITION: NODE eq:higher-order-pB-ptwise-bd
REASON: Source-labeled Higher order p_B ptwise bd.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:cor:curvature-higher-regularity-estimates
KIND: corollary
SOURCE: Yang-Mills_Global.tex#cor:curvature-higher-regularity-estimates@L4447-L4452
DISPOSITION: NODE cor:curvature-higher-regularity-estimates
REASON: Source-labeled Curvature higher regularity estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:cor:curvature-higher-regularity-estimates#midpoint-formula
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#cor:curvature-higher-regularity-estimates#midpoint-formula@L4458-L4461
DISPOSITION: NODE cor:curvature-higher-regularity-estimates#midpoint-formula
REASON: Reviewed source unit for Midpoint formula.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:cor:curvature-higher-regularity-estimates#gaussian-integral
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#cor:curvature-higher-regularity-estimates#gaussian-integral@L4462-L4465
DISPOSITION: NODE cor:curvature-higher-regularity-estimates#gaussian-integral
REASON: Reviewed source unit for Gaussian integral.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:cor:curvature-higher-regularity-estimates#integrate-and-close
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#cor:curvature-higher-regularity-estimates#integrate-and-close@L4467-L4483
DISPOSITION: NODE cor:curvature-higher-regularity-estimates#integrate-and-close
REASON: Reviewed source unit for Integrate and close.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-with-curvature-higher-regularity#difference-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-with-curvature-higher-regularity#difference-equation@L4486-L4490
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#difference-equation
REASON: Reviewed source unit for Difference equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-with-curvature-higher-regularity
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-with-curvature-higher-regularity@L4492-L4516
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity
REASON: Source-labeled Covariant heat equation with curvature higher regularity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:covariant-heat-equation-curvature-intermediate-difference-zeroth-order-1
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covariant-heat-equation-curvature-intermediate-difference-zeroth-order-1@L4500-L4503
DISPOSITION: NODE eq:covariant-heat-equation-curvature-intermediate-difference-zeroth-order-1
REASON: Source-labeled Covariant heat equation curvature intermediate difference zeroth order 1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:covariant-heat-equation-curvature-intermediate-difference-zeroth-order-2
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covariant-heat-equation-curvature-intermediate-difference-zeroth-order-2@L4526-L4530
DISPOSITION: NODE eq:covariant-heat-equation-curvature-intermediate-difference-zeroth-order-2
REASON: Source-labeled Covariant heat equation curvature intermediate difference zeroth order 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:covariant-heat-equation-with-curvature-higher-regularity
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covariant-heat-equation-with-curvature-higher-regularity@L4504-L4515
DISPOSITION: NODE eq:covariant-heat-equation-with-curvature-higher-regularity
REASON: Source-labeled Covariant heat equation with curvature higher regularity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-with-curvature-higher-regularity#first-derivative-equation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-with-curvature-higher-regularity#first-derivative-equation@L4532-L4535
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#first-derivative-equation
REASON: Reviewed source unit for First derivative equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-with-curvature-higher-regularity#first-derivative-estimate
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-with-curvature-higher-regularity#first-derivative-estimate@L4536-L4550
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#first-derivative-estimate
REASON: Reviewed source unit for First derivative estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-with-curvature-higher-regularity#commuted-equation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-with-curvature-higher-regularity#commuted-equation@L4560-L4569
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#commuted-equation
REASON: Reviewed source unit for Commuted equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-with-curvature-higher-regularity#weighted-induction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-with-curvature-higher-regularity#weighted-induction@L4570-L4577
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#weighted-induction
REASON: Reviewed source unit for Weighted induction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-with-curvature-higher-regularity#top-curvature
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-with-curvature-higher-regularity#top-curvature@L4577-L4587
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#top-curvature
REASON: Reviewed source unit for Top curvature.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-with-curvature-higher-regularity#mixed-remainder
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-with-curvature-higher-regularity#mixed-remainder@L4587-L4592
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#mixed-remainder
REASON: Reviewed source unit for Mixed remainder.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:covariant-heat-equation-with-curvature-higher-regularity#phi-remainder
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:covariant-heat-equation-with-curvature-higher-regularity#phi-remainder@L4599-L4599
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#phi-remainder
REASON: Reviewed source unit for Phi remainder.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-ptwise-bds
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:qB-ptwise-bds@L4350-L4359
DISPOSITION: NODE prop:qB-ptwise-bds
REASON: Source-labeled Q_B ptwise bds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-ptwise-bds#duhamel-ratio
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-ptwise-bds#duhamel-ratio@L4617-L4630
DISPOSITION: NODE prop:qB-ptwise-bds#duhamel-ratio
REASON: Reviewed source unit for Duhamel ratio.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-ptwise-bds#bounded-relative-ratio
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-ptwise-bds#bounded-relative-ratio@L4617-L4620
DISPOSITION: NODE prop:qB-ptwise-bds#bounded-relative-ratio
REASON: Reviewed source unit for Bounded relative ratio.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:psi-zeroth-order-estimate-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:psi-zeroth-order-estimate-intermediate@L4612-L4615
DISPOSITION: NODE eq:psi-zeroth-order-estimate-intermediate
REASON: Source-labeled Psi zeroth order estimate intermediate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-ptwise-bds#midpoint-regularity
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-ptwise-bds#midpoint-regularity@L4633-L4639
DISPOSITION: NODE prop:qB-ptwise-bds#midpoint-regularity
REASON: Reviewed source unit for Midpoint regularity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-ptwise-bds#curvature-size-split
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-ptwise-bds#curvature-size-split@L4639-L4646
DISPOSITION: NODE prop:qB-ptwise-bds#curvature-size-split
REASON: Reviewed source unit for Curvature size split.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-ptwise-bds#positive-order-closure
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-ptwise-bds#positive-order-closure@L4355-L4358
DISPOSITION: NODE prop:qB-ptwise-bds#positive-order-closure
REASON: Reviewed source unit for Positive order closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:qB-pB-difference-pointwise-bounds
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:qB-pB-difference-pointwise-bounds@L4355-L4358
DISPOSITION: NODE eq:qB-pB-difference-pointwise-bounds
REASON: Source-labeled Q_B p_B difference pointwise bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:qB-ptwise-bounds
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:qB-ptwise-bounds@L4350-L4354
DISPOSITION: NODE eq:qB-ptwise-bounds
REASON: Source-labeled Q_B ptwise bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-ptwise-bds#zeroth-absolute-absorption
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-ptwise-bds#zeroth-absolute-absorption@L4350-L4354
DISPOSITION: NODE prop:qB-ptwise-bds#zeroth-absolute-absorption
REASON: Reviewed source unit for Zeroth absolute absorption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-ptwise-bds#gronwall-coefficient
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-ptwise-bds#gronwall-coefficient@L4650-L4652
DISPOSITION: NODE prop:qB-ptwise-bds#gronwall-coefficient
REASON: Reviewed source unit for Gronwall coefficient.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:cor:higher-regularity-with-curvature
KIND: corollary
SOURCE: Yang-Mills_Global.tex#cor:higher-regularity-with-curvature@L4656-L4670
DISPOSITION: NODE cor:higher-regularity-with-curvature
REASON: Source-labeled Higher regularity with curvature.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:cor:higher-regularity-with-curvature#decomposition
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#cor:higher-regularity-with-curvature#decomposition@L4672-L4674
DISPOSITION: NODE cor:higher-regularity-with-curvature#decomposition
REASON: Reviewed source unit for Decomposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:cor:higher-regularity-with-curvature#zeroth-absorption
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#cor:higher-regularity-with-curvature#zeroth-absorption@L4674-L4679
DISPOSITION: NODE cor:higher-regularity-with-curvature#zeroth-absorption
REASON: Reviewed source unit for Zeroth absorption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:cor:heat-equations-comparison
KIND: corollary
SOURCE: Yang-Mills_Global.tex#cor:heat-equations-comparison@L4684-L4697
DISPOSITION: NODE cor:heat-equations-comparison
REASON: Source-labeled Heat equations comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:cor:heat-equations-comparison#pointwise-in-time
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#cor:heat-equations-comparison#pointwise-in-time@L4699-L4702
DISPOSITION: NODE cor:heat-equations-comparison#pointwise-in-time
REASON: Reviewed source unit for Pointwise in time.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:e:heat-equations-comparison
KIND: display
SOURCE: Yang-Mills_Global.tex#e:heat-equations-comparison@L4692-L4696
DISPOSITION: NODE e:heat-equations-comparison
REASON: Source-labeled Heat equations comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:notation:dagger
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:dagger@L4714-L4720
DISPOSITION: NODE notation:dagger
REASON: Source-labeled Dagger.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq-cov-dagger
KIND: definition
SOURCE: Yang-Mills_Global.tex#eq-cov-dagger@L4715-L4719
DISPOSITION: NODE eq-cov-dagger
REASON: Source-labeled Cov dagger.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:notation:dagger#independent-variables
KIND: display
SOURCE: Yang-Mills_Global.tex#notation:dagger#independent-variables@L4724-L4725
DISPOSITION: NODE notation:dagger#independent-variables
REASON: Reviewed source unit for Independent variables.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:dagger-fq
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:dagger-fq@L4725-L4729
DISPOSITION: NODE eq:dagger-fq
REASON: Source-labeled Derivative transfer to Q.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:eq:dagger-fp
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:dagger-fp@L4725-L4729
DISPOSITION: NODE eq:dagger-fp
REASON: Source-labeled Derivative transfer to P.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds@L4734-L4743
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds
REASON: Source-labeled Mixed covariant derivatives in both spatial variables.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#scalar-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#scalar-bound@L4736-L4739
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#scalar-bound
REASON: Reviewed source unit for Scalar bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#one-form-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#one-form-bound@L4736-L4736
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#one-form-bound
REASON: Reviewed source unit for One form bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:adjoints-backwards-heat-equations
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:adjoints-backwards-heat-equations@L4747-L4754
DISPOSITION: NODE lemma:adjoints-backwards-heat-equations
REASON: Source-labeled Adjoints backwards heat equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:adjoints-backwards-heat-equations#dual-evolution
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:adjoints-backwards-heat-equations#dual-evolution@L4756-L4764
DISPOSITION: NODE lemma:adjoints-backwards-heat-equations#dual-evolution
REASON: Reviewed source unit for Dual evolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:adjoints-backwards-heat-equations#scalar-dual-evolution
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:adjoints-backwards-heat-equations#scalar-dual-evolution@L4747-L4753
DISPOSITION: NODE lemma:adjoints-backwards-heat-equations#scalar-dual-evolution
REASON: Reviewed source unit for Scalar dual evolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:adjoints-backwards-heat-equations#self-adjointness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:adjoints-backwards-heat-equations#self-adjointness@L4764-L4768
DISPOSITION: NODE lemma:adjoints-backwards-heat-equations#self-adjointness
REASON: Reviewed source unit for Self adjointness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:covd-dagger-adjoint-relation
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:covd-dagger-adjoint-relation@L4773-L4779
DISPOSITION: NODE lemma:covd-dagger-adjoint-relation
REASON: Source-labeled Covd dagger adjoint relation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:kernel:def-trep
KIND: definition
SOURCE: Yang-Mills_Global.tex#kernel:def-trep@L4792-L4798
DISPOSITION: NODE kernel:def-trep
REASON: Source-labeled Weighted reversed curvature norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:time-reversal-higher-regularity
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:time-reversal-higher-regularity@L4802-L4826
DISPOSITION: EXCLUDED
REASON: The proof uses the individual equation or inequality recorded at its consumer. This record contains the encompassing lemma or remark.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:lemma:time-reversal-higher-regularity#one-form-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#lemma:time-reversal-higher-regularity#one-form-bound@L4802-L4816
DISPOSITION: NODE lemma:time-reversal-higher-regularity#one-form-bound
REASON: Reviewed source unit for One form bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:time-reversal-higher-regularity#scalar-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#lemma:time-reversal-higher-regularity#scalar-bound@L4817-L4825
DISPOSITION: NODE lemma:time-reversal-higher-regularity#scalar-bound
REASON: Reviewed source unit for Scalar bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:time-reversal-higher-regularity#base
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:time-reversal-higher-regularity#base@L4828-L4828
DISPOSITION: NODE lemma:time-reversal-higher-regularity#base
REASON: Reviewed source unit for Base.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:time-reversal-higher-regularity#backward-commutator
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:time-reversal-higher-regularity#backward-commutator@L4828-L4831
DISPOSITION: NODE lemma:time-reversal-higher-regularity#backward-commutator
REASON: Reviewed source unit for Backward commutator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:time-reversal-higher-regularity#double-weight-application
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:time-reversal-higher-regularity#double-weight-application@L4832-L4837
DISPOSITION: NODE lemma:time-reversal-higher-regularity#double-weight-application
REASON: Reviewed source unit for Double weight application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:time-reversal-higher-regularity#predecessor-dissipation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:time-reversal-higher-regularity#predecessor-dissipation@L4838-L4847
DISPOSITION: NODE lemma:time-reversal-higher-regularity#predecessor-dissipation
REASON: Reviewed source unit for Predecessor dissipation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:lemma:time-reversal-higher-regularity#commutator-forcing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:time-reversal-higher-regularity#commutator-forcing@L4847-L4853
DISPOSITION: NODE lemma:time-reversal-higher-regularity#commutator-forcing
REASON: Reviewed source unit for Commutator forcing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#time-endpoint-cases
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#time-endpoint-cases@L4859-L4859
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#time-endpoint-cases
REASON: Reviewed source unit for Time endpoint cases.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#scalar-time-endpoint-cases
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#scalar-time-endpoint-cases@L4859-L4859
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#scalar-time-endpoint-cases
REASON: Reviewed source unit for Scalar time endpoint cases.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#one-form-time-endpoint-cases
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#one-form-time-endpoint-cases@L4859-L4859
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#one-form-time-endpoint-cases
REASON: Reviewed source unit for One form time endpoint cases.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#midpoint-adjoint-evolution
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#midpoint-adjoint-evolution@L4859-L4859
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#midpoint-adjoint-evolution
REASON: Reviewed source unit for Midpoint adjoint evolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#shifted-reversal
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#shifted-reversal@L4882-L4890
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#shifted-reversal
REASON: Reviewed source unit for Shifted reversal.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#reversed-weighted-estimate
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#reversed-weighted-estimate@L4891-L4895
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#reversed-weighted-estimate
REASON: Reviewed source unit for Reversed weighted estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#midpoint-gaussian
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#midpoint-gaussian@L4896-L4900
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#midpoint-gaussian
REASON: Reviewed source unit for Midpoint gaussian.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#weighted-terminal-value
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#weighted-terminal-value@L4901-L4910
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#weighted-terminal-value
REASON: Reviewed source unit for Weighted terminal value.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#reverse-curvature-norm
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#reverse-curvature-norm@L4911-L4918
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#reverse-curvature-norm
REASON: Reviewed source unit for Reverse curvature norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:prop:qB-mixed-derivatives-ptwise-bounds#time-loss
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:qB-mixed-derivatives-ptwise-bounds#time-loss@L4919-L4928
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#time-loss
REASON: Reviewed source unit for Time loss.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:section:main-heat
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:main-heat@L1433-L1433
DISPOSITION: EXCLUDED
REASON: Section navigation only.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:remark:main-thm-ptwise-bds
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#remark:main-thm-ptwise-bds@L1502-L1508
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:section:covariant-heat-kernel-estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:covariant-heat-kernel-estimates@L4019-L4019
DISPOSITION: EXCLUDED
REASON: Section navigation only.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:remark:Fpert-controls-perturbation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#remark:Fpert-controls-perturbation@L4054-L4054
DISPOSITION: EXCLUDED
REASON: Motivation for quantitative estimates; no standalone assertion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:subsection:covariant-heat-kernel-estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#subsection:covariant-heat-kernel-estimates@L4328-L4328
DISPOSITION: EXCLUDED
REASON: Section navigation only.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:section:mixed-derivative-heat-kernel-estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:mixed-derivative-heat-kernel-estimates@L4710-L4710
DISPOSITION: EXCLUDED
REASON: Section navigation only.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#intro-setup
KIND: display
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-setup@L1433-L1446
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-foundations#intro-dual-equations
KIND: display
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-dual-equations@L1441-L1450
DISPOSITION: NODE eq:intro-covariant-heat-equation, eq:intro-covariant-heat-equation-with-curvature
REASON: The scalar and one-form displays include the component-free restatement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#intro-curvature-norm-displays
KIND: display
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-curvature-norm-displays@L1478-L1485
DISPOSITION: NODE def:Fnorm
REASON: The weighted sum, order-zero specialization and shorthand are parts of the definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#intro-bc24-comparison
KIND: citation
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-bc24-comparison@L1506-L1506
DISPOSITION: EXCLUDED
REASON: Historical comparison of conclusions and source styles.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#intro-energy-and-approximate-identity
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-energy-and-approximate-identity@L1511-L1539
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-foundations#intro-bc24-localization
KIND: citation
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-bc24-localization@L1541-L1543
DISPOSITION: EXCLUDED
REASON: Historical observation about the localization method.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#intro-inhomogeneous-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-inhomogeneous-proof@L1545-L1563
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-foundations#intro-uncut-parametrix-transfer
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-uncut-parametrix-transfer@L1567-L1586
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream. The introductory uncut parametrix claim has a cutoff-support gap at L1573–L1577. Root consumers use the detailed cutoff parametrix in §4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-foundations#intro-avramidi-comparison
KIND: citation
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-avramidi-comparison@L1605-L1605
DISPOSITION: EXCLUDED
REASON: Historical comparison concerning covariantly constant curvature.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#intro-near-ym-proposed-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-near-ym-proposed-equation@L1609-L1611
DISPOSITION: EXCLUDED
REASON: The next paragraph qualifies this proposed all-perturbative equation. The operative corrected comparison is inventoried separately.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#intro-near-ym-operator-correction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#intro-near-ym-operator-correction@L1608-L1612
DISPOSITION: EXCLUDED
REASON: Section 2.1 summarizes the detailed §4 kernel statements and proofs used downstream.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-foundations#opening-operator-norms
KIND: definition
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-operator-norms@L4038-L4040
DISPOSITION: EXCLUDED
REASON: Opening notation for operator norms on V and V^d. The graph conventions record the norm exactly, including for the coefficient-one bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-foundations#opening-recalled-curvature-norm
KIND: display
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-recalled-curvature-norm@L4043-L4051
DISPOSITION: NODE def:Fnorm
REASON: Recall of the same weighted norm, order-zero specialization and shorthand.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#opening-BC24-power-citation
KIND: citation
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-BC24-power-citation@L4095-L4095
DISPOSITION: NODE ext:BC24-power-chain-rule, prop:monotonicity#power
REASON: Reference for the Lᵖ calculation; the factorized zero-set interpretation is separately exposed.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#opening-Ni-citation
KIND: citation
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-Ni-citation@L4210-L4213
DISPOSITION: NODE ext:Ni2008-li-yau, lemma:higher-regularity-abstract#weight-gradient-absorption
REASON: The Li–Yau inequality is a direct input to the nonconstant K gradient bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#opening-commented-Laplacian-simplification
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-commented-Laplacian-simplification@L4221-L4224
DISPOSITION: EXCLUDED
REASON: The proposed simplification appears only in inactive TeX comments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#opening-inactive-smallness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-inactive-smallness@L4231-L4231
DISPOSITION: EXCLUDED
REASON: The old smallness hypothesis is inactive TeX. The live result uses Gronwall.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#opening-absolute-weight-and-gronwall
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-absolute-weight-and-gronwall@L4238-L4258
DISPOSITION: NODE eq:higher-regularity-abstract-alternative, lemma:higher-regularity-abstract-small-Lt1-Lxinfty#energy-gronwall
REASON: The forcing norm terms, unweighted square energy and Gronwall application form this closure. The commented L4257 smallness argument is tracked separately as inactive.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#opening-stronger-weight-case-split
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-stronger-weight-case-split@L4317-L4325
DISPOSITION: NODE remark:Fpert-less-time-weight#zeroth-l1-case-split, eq:Fpert-estimate-under-more-stringent-Fpert
REASON: Both cases establish the zeroth L¹ term; the other weights use the norm definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-translation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-translation@L4333-L4335
DISPOSITION: NODE subsection:covariant-heat-kernel-estimates#basepoint-translation
REASON: Forward-unshifted results extend to translated intervals and source points with shifted norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-scalar-weighted-induction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-scalar-weighted-induction@L4379-L4418
DISPOSITION: NODE prop:covariant-heat-equation-higher-regularity#base-order, prop:covariant-heat-equation-higher-regularity#commuted-equation, prop:covariant-heat-equation-higher-regularity#weighted-step, prop:covariant-heat-equation-higher-regularity#lower-remainder
REASON: Base absorption, differentiated equation, weighted induction and lower derivative forcing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-p-midpoint-and-terminal
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-p-midpoint-and-terminal@L4422-L4442
DISPOSITION: NODE prop:pB-ptwise-bounds#sharp-comparison, eq:pB-ptwise-bounds-p1, prop:pB-ptwise-bounds#terminal-evaluation, prop:pB-ptwise-bounds#midpoint-data, eq:higher-order-pB-ptwise-bd, subsection:covariant-heat-kernel-estimates#terminal-weight-application
REASON: Sharp kernel comparison, positive ordinary weight eligibility, midpoint norms and terminal Gaussian evaluation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-diamagnetic-citation
KIND: citation
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-diamagnetic-citation@L4423-L4423
DISPOSITION: NODE prop:pB-ptwise-bounds#sharp-comparison, eq:zeroth-order-pB-ptwise-bd
REASON: The source invokes distributional diamagnetism. The passage from smooth data to the kernel is the sharp-comparison obligation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-curvature-induction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-curvature-induction@L4456-L4484
DISPOSITION: NODE cor:curvature-higher-regularity-estimates#midpoint-formula, cor:curvature-higher-regularity-estimates#gaussian-integral, cor:curvature-higher-regularity-estimates#integrate-and-close
REASON: Curvature reproduction, Gaussian integral, factorization and factorial closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-difference-system
KIND: display
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-difference-system@L4486-L4497
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#difference-equation, prop:covariant-heat-equation-with-curvature-higher-regularity
REASON: The difference PDE and the general coupled initial-value hypotheses.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-curvature-forcing-norm
KIND: display
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-curvature-forcing-norm@L4504-L4515
DISPOSITION: NODE eq:covariant-heat-equation-with-curvature-higher-regularity
REASON: The norm N_k(G) is the forcing part of the weighted bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-curvature-first-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-curvature-first-derivative@L4532-L4550
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#first-derivative-equation, prop:covariant-heat-equation-with-curvature-higher-regularity#first-derivative-estimate
REASON: The base derivative estimates retain the curvature factor on the scalar input.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-curvature-higher-remainders
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-curvature-higher-remainders@L4560-L4600
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#commuted-equation, prop:covariant-heat-equation-with-curvature-higher-regularity#weighted-induction, prop:covariant-heat-equation-with-curvature-higher-regularity#top-curvature, prop:covariant-heat-equation-with-curvature-higher-regularity#mixed-remainder, prop:covariant-heat-equation-with-curvature-higher-regularity#phi-remainder
REASON: The commuted equation, two local remainder families, weighted application, and omitted scalar-forcing details.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-q-duhamel-and-ratio
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-q-duhamel-and-ratio@L4607-L4632
DISPOSITION: NODE prop:covariant-heat-equation-with-curvature-higher-regularity#difference-equation, prop:qB-ptwise-bds#duhamel-ratio, prop:qB-ptwise-bds#bounded-relative-ratio, eq:psi-zeroth-order-estimate-intermediate, prop:qB-ptwise-bds#zeroth-absolute-absorption
REASON: Common Dirac trace, Duhamel, relative short-time prerequisite, Gronwall, and zeroth absolute estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-q-weighted-and-coefficient
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-q-weighted-and-coefficient@L4633-L4652
DISPOSITION: NODE prop:qB-ptwise-bds#midpoint-regularity, prop:qB-ptwise-bds#curvature-size-split, prop:qB-ptwise-bds#positive-order-closure, prop:qB-ptwise-bds#gronwall-coefficient
REASON: Weighted midpoint interval, both curvature-size cases, analogous terminal calculation and shared coefficient.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-curved-forced-solution
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-curved-forced-solution@L4671-L4680
DISPOSITION: NODE cor:higher-regularity-with-curvature#decomposition, cor:higher-regularity-with-curvature#zeroth-absorption
REASON: No-potential/curvature decomposition and zeroth exponential absorption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-comparison-time-weights
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-comparison-time-weights@L4699-L4708
DISPOSITION: NODE cor:heat-equations-comparison#pointwise-in-time, e:heat-equations-comparison
REASON: Same initial data allow pointwise comparison and the stronger curvature weight yields the time gain.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-cross-variable-commutation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-cross-variable-commutation@L4722-L4725
DISPOSITION: NODE notation:dagger, notation:dagger#independent-variables
REASON: Independent covariant variables commute because their actions are on opposite sides; target-time and fiber adjoint conventions are distinct.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-transfer-identities
KIND: display
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-transfer-identities@L4725-L4729
DISPOSITION: NODE eq:dagger-fq, eq:dagger-fp
REASON: Periodic integration by parts transfers the source word in reverse order for each carrier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-adjoint-evolution
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-adjoint-evolution@L4755-L4769
DISPOSITION: NODE lemma:adjoints-backwards-heat-equations#dual-evolution, lemma:adjoints-backwards-heat-equations#scalar-dual-evolution, lemma:adjoints-backwards-heat-equations#self-adjointness
REASON: Terminal reproducing equations, metric connection Laplacian and curvature symmetry.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-adjoint-word-comparison
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-adjoint-word-comparison@L4773-L4788
DISPOSITION: NODE lemma:covd-dagger-adjoint-relation
REASON: The first-order pointwise relation and its iteration supply the exact (−1)^m factor while preserving the order of the fixed word.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-reversal-norm-setup
KIND: definition
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-reversal-norm-setup@L4790-L4798
DISPOSITION: NODE kernel:def-trep
REASON: The reversed weights measure the opposite-endpoint curvature behavior.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-reversal-energy-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-reversal-energy-proof@L4827-L4854
DISPOSITION: NODE lemma:time-reversal-higher-regularity#base, lemma:time-reversal-higher-regularity#backward-commutator, lemma:time-reversal-higher-regularity#double-weight-application, lemma:time-reversal-higher-regularity#predecessor-dissipation, lemma:time-reversal-higher-regularity#commutator-forcing, lemma:time-reversal-higher-regularity#scalar-bound
REASON: Base and higher induction, double weight, mixed derivative curvature contributions, and scalar proof by analogy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-endpoint-branches
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-endpoint-branches@L4859-L4859
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#time-endpoint-cases, prop:qB-mixed-derivatives-ptwise-bounds#scalar-time-endpoint-cases, prop:qB-mixed-derivatives-ptwise-bounds#one-form-time-endpoint-cases
REASON: At zero source time, vacuity for positive source derivative and separate P and Q forward estimates for zero source derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-inactive-midpoint-route
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-inactive-midpoint-route@L4860-L4868
DISPOSITION: EXCLUDED
REASON: A proposed alternate presentation occurs only in TeX comments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-composed-and-reversed-midpoint
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-composed-and-reversed-midpoint@L4869-L4895
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#midpoint-adjoint-evolution, prop:qB-mixed-derivatives-ptwise-bounds#shifted-reversal, prop:qB-mixed-derivatives-ptwise-bounds#reversed-weighted-estimate, prop:qB-mixed-derivatives-ptwise-bounds#scalar-bound
REASON: Adjoint midpoint composition, reversal, and closed-interval weighted estimate. The P proof is mapped by analogy at L4859 and uses the active Q calculation for comparable evidence. The scalar argument is unprinted.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-gaussian-and-terminal-value
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-gaussian-and-terminal-value@L4896-L4910
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#midpoint-gaussian, prop:qB-mixed-derivatives-ptwise-bounds#weighted-terminal-value, subsection:covariant-heat-kernel-estimates#terminal-weight-application
REASON: Scalar localization on a comparable half-step, missing Gaussian integration, terminal value and weight eligibility.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-inactive-terminal-limit
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-inactive-terminal-limit@L4902-L4905
DISPOSITION: EXCLUDED
REASON: The standalone display for the terminal limit is inactive TeX. The cited localization lemma captures the active use.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#mixed-reverse-weights-and-time-loss
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#mixed-reverse-weights-and-time-loss@L4911-L4929
DISPOSITION: NODE prop:qB-mixed-derivatives-ptwise-bounds#reverse-curvature-norm, prop:qB-mixed-derivatives-ptwise-bounds#time-loss
REASON: Change of variables yields the original-origin curvature norm, and the final time powers yield the minimum loss.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#opening-pointwise-Bochner-calculation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-pointwise-Bochner-calculation@L4091-L4095
DISPOSITION: NODE eq:covariant-monotonicity-square, prop:monotonicity#power
REASON: The time evolution and Leibniz rule give the square and general-power formulas.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#opening-weighted-energy-forcing-expansion
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-weighted-energy-forcing-expansion@L4182-L4196
DISPOSITION: NODE eq:higher-regularity-time-weighted-abstract-intermediate
REASON: Expand the paired forcing in the weighted energy and bound separate curvature and G terms by Hölder–Young.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#forward-curvature-zeroth-stronger-estimate-proof
KIND: display
SOURCE: Yang-Mills_Global.tex#heat-foundations#forward-curvature-zeroth-stronger-estimate-proof@L4518-L4525
DISPOSITION: NODE eq:covariant-heat-equation-curvature-intermediate-difference-zeroth-order-1
REASON: The proof repeats the stronger zeroth estimate, first with ||K^(1/2)Fφ|| in the forcing norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:heat-foundations#opening-inactive-smallness-argument
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-foundations#opening-inactive-smallness-argument@L4257-L4257
DISPOSITION: EXCLUDED
REASON: The smallness-based absorption argument is an inactive TeX comment. The active proof uses Gronwall at L4256 and unweighted forcing estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_foundations
REVIEWER: codex:/root/heat_foundations_review

ITEM: inv:section:parallel-transport-estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:parallel-transport-estimates@L4932-L4934
DISPOSITION: EXCLUDED
REASON: Reviewed grouped inventory: section:parallel-transport-estimates and summary. Excluded. Section delimiter and preview.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#curvature-contractions
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#curvature-contractions@L4936-L4956
DISPOSITION: NODE section:parallel-transport-estimates#curvature-contractions
REASON: Reviewed grouped inventory: Space-time curvature conventions, displayed contractions, remark:curvature-as-operator-genV. section:parallel-transport-estimates#curvature-contractions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#transport-variation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#transport-variation@L4958-L4989
DISPOSITION: NODE lemma:covd-parallel-transport#first-variation-equation, lemma:covd-parallel-transport#second-variation-equation, lemma:covd-parallel-transport
REASON: Reviewed grouped inventory: lemma:covd-parallel-transport, two integral identities, pullback calculations, integration with vanishing initial terms. Lemma and its #first-variation-equation and #second-variation-equation steps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#transported-curvature
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#transported-curvature@L4992-L5013
DISPOSITION: NODE lemma:pt-curvature-commutators#transported-curvature, lemma:pt-curvature-commutators#first-variation-remainder
REASON: The first two transported-curvature identities are retained with their own nodes. The third stationary identity belongs to the optional exact-model branch identified at L5479 and L5563.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#transport-derivative-outputs
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#transport-derivative-outputs@L5020-L5058
DISPOSITION: NODE eq:covd-parallel-transport-estimate, eq:time-derivative-parallel-transport-estimate, eq:cov-laplacian-parallel-transport-estimate
REASON: Retain the three displayed derivative projections through the listed targets, with the divergence calculation covered by its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#transport-divergence-and-ray
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#transport-divergence-and-ray@L5033-L5057
DISPOSITION: NODE eq:covd-parallel-transport-intermediate, lemma:covd-parallel-transport-estimate#flow-divergence-contraction
REASON: Reviewed grouped inventory: eq:covd-parallel-transport-intermediate, traced integral identity and flow contraction. Intermediate node and lemma:covd-parallel-transport-estimate#flow-divergence-contraction; trace consumed directly by Laplacian output. Precise source spans 5033–5039,5047–5057.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#triangle-transport-statement
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#triangle-transport-statement@L5063-L5074
DISPOSITION: NODE lemma:parallel-transport-approximate-semigroup
REASON: Reviewed grouped inventory: lemma:parallel-transport-approximate-semigroup and eq:pt-approximate-semigroup-norm-assumption. Lemma node. The named norm condition is a local premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#triangle-last-edge
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#triangle-last-edge@L5078-L5110
DISPOSITION: NODE lemma:parallel-transport-approximate-semigroup#triangle-and-transport
REASON: Reviewed grouped inventory: Transport along the last edge and distance controlled by \(\rho\). lemma:parallel-transport-approximate-semigroup#triangle-and-transport. Precise source spans 5078–5096,5106–5110.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#triangle-integrals
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#triangle-integrals@L5097-L5118
DISPOSITION: NODE eq:parallel-transport-approximate-semigroup-intermediate-1, eq:parallel-transport-approximate-semigroup-intermediate-2, eq:parallel-transport-approximate-semigroup-intermediate-3
REASON: Reviewed grouped inventory: eq:parallel-transport-approximate-semigroup-intermediate-1, eq:parallel-transport-approximate-semigroup-intermediate-2, eq:parallel-transport-approximate-semigroup-intermediate-3. Nodes of the same IDs. Precise source spans 5097–5105,5110–5118.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:section:heat-kernel-parametrix
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:heat-kernel-parametrix@L5121-L5123
DISPOSITION: EXCLUDED
REASON: Reviewed grouped inventory: section:heat-kernel-parametrix, introductory BGV2004 and leading kernel terminology. Excluded as technical nodes. Structural heading and background citation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#ptcutoff
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#ptcutoff@L5126-L5128
DISPOSITION: NODE def:ptcutoff
REASON: Reviewed grouped inventory: def:ptcutoff and torus / two-point conventions. Definition node of the same ID.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#scalar-parametrix-and-intro-transfer
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#scalar-parametrix-and-intro-transfer@L5130-L5154
DISPOSITION: NODE eq:pB-parametrix-zeroth-order-estimate, eq:pB-parametrix-first-order-estimate, prop:pB-parametrix
REASON: Retain the cutoff parametrix and both of its estimate orders. The grouped range also mentions the introductory uncut transfer, recorded as excluded because no retained root step consumes it.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#scalar-higher-derivative-remark
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#scalar-higher-derivative-remark@L5155-L5157
DISPOSITION: EXCLUDED
REASON: A qualitative interpretation or explanatory limitation. The estimates use the explicit cutoff parametrix or Mehler calculation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#shifted-parametrix-statements
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#shifted-parametrix-statements@L5159-L5182
DISPOSITION: NODE eq:pB-parametrix-t-s-power, eq:covd-pB-parametrix-t-s-power, eq:qB-parametrix-t-s-power, cor:pB-qB-parametrix
REASON: Reviewed grouped inventory: cor:pB-qB-parametrix, eq:Fnorm-more-stringent-assumption, local \(\mathcal N(B,L,s,t)\), eq:pB-parametrix-t-s-power, eq:covd-pB-parametrix-t-s-power and eq:qB-parametrix-t-s-power. Corollary and three labeled output nodes. Norm premise and local abbreviation inside corollary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#scalar-remainder-equation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#scalar-remainder-equation@L5184-L5216
DISPOSITION: NODE eq:pB-parametrix-equation
REASON: Reviewed grouped inventory: Product expansion, path cancellation, residual \(R\), eq:pB-parametrix-equation and its initial trace. Node eq:pB-parametrix-equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#scalar-remainder-duhamel
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#scalar-remainder-duhamel@L5224-L5234
DISPOSITION: NODE prop:pB-parametrix#forced-kernel-representation
REASON: Reviewed grouped inventory: \(I_m,I_r\) Duhamel split. prop:pB-parametrix#forced-kernel-representation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#main-forcing-and-moments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#main-forcing-and-moments@L5235-L5249
DISPOSITION: NODE prop:pB-parametrix#main-gaussian-moments, prop:pB-parametrix#main-term
REASON: Reviewed grouped inventory: \(J_m\), diamagnetic estimate, pointwise \(pJ_m\) forcing before propagation, two Gaussian moments and main term. prop:pB-parametrix#main-gaussian-moments, prop:pB-parametrix#main-term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#periodization-and-cutoff-forcing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#periodization-and-cutoff-forcing@L5249-L5265
DISPOSITION: NODE prop:pB-parametrix#cutoff-and-periodization-error, eq:pB-parametrix-zeroth-order-estimate
REASON: Reviewed grouped inventory: \(J_r\), pointwise remainder envelope, annulus and periodicity estimates and integrated error. prop:pB-parametrix#cutoff-and-periodization-error and combination at eq:pB-parametrix-zeroth-order-estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#differentiated-scalar-propagation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#differentiated-scalar-propagation@L5267-L5272
DISPOSITION: NODE eq:pB-parametrix-first-order-estimate
REASON: Reviewed grouped inventory: Output derivative on the propagated kernel, omitted analogous integration. eq:pB-parametrix-first-order-estimate including its gap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#weighted-shift
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#weighted-shift@L5274-L5301
DISPOSITION: NODE cor:pB-qB-parametrix#shift-and-weighted-control, eq:pB-parametrix-t-s-power
REASON: Reviewed grouped inventory: Shift of origin, \(\mathcal N\) comparison. cor:pB-qB-parametrix#shift-and-weighted-control and eq:pB-parametrix-t-s-power.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#leading-factor-leibniz
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#leading-factor-leibniz@L5303-L5312
DISPOSITION: NODE cor:pB-qB-parametrix#derivatives-of-cutoff-and-transport, eq:covd-pB-parametrix-t-s-power
REASON: Reviewed grouped inventory: Leibniz corrections and annular derivatives. cor:pB-qB-parametrix#derivatives-of-cutoff-and-transport and eq:covd-pB-parametrix-t-s-power.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#curvature-kernel-difference
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#curvature-kernel-difference@L5315-L5331
DISPOSITION: NODE eq:qB-parametrix-t-s-power
REASON: Reviewed grouped inventory: \(q_B-p_B\) interpolation by triangle inequality. eq:qB-parametrix-t-s-power.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:section:perturbing-around-YM-connection
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:perturbing-around-YM-connection@L5336-L5343
DISPOSITION: EXCLUDED
REASON: Reviewed grouped inventory: section:perturbing-around-YM-connection and preview. Excluded as technical nodes. Structural delimiter and basepoint / local-chart conventions carried into records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#polar-coordinates
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#polar-coordinates@L5345-L5354
DISPOSITION: NODE notation:polar-coord
REASON: Reviewed grouped inventory: notation:polar-coord. Definition node of same ID.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#scalar-mehler-model
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#scalar-mehler-model@L5356-L5366
DISPOSITION: NODE eq:mehler-kernel-formula, eq:mehler-equation
REASON: Reviewed grouped inventory: eq:mehler-kernel-formula, \(\lambda=0\) limit and eq:mehler-equation. Nodes of same IDs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#phased-mehler-model
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#phased-mehler-model@L5367-L5377
DISPOSITION: NODE eq:mehler-theta-equation#phase-kernel, eq:mehler-theta-equation
REASON: Reviewed grouped inventory: Phased scalar formula, coincidence at the basepoint, eq:mehler-theta-equation. Equation and eq:mehler-theta-equation#phase-kernel definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#model-operators-and-curvature-block
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#model-operators-and-curvature-block@L5380-L5402
DISPOSITION: NODE def:YMpert-operators, def:YMpert-operators#curvature-block
REASON: Reviewed grouped inventory: def:YMpert-operators, operators \(J_X,\mathcal L_X,\mathcal L_X^\theta,\mathcal L_X^F,\mathcal L_X^{F,\theta}\), self-adjointness/curvature matching, spectral preview. Definition and its #curvature-block observation. Spectral preview part of the subsequent construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#model-kernel-characterizations
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#model-kernel-characterizations@L5403-L5424
DISPOSITION: NODE defn:s_B_eq
REASON: Reviewed grouped inventory: defn:s_B_eq, four kernel equations, eq:fs-B-F-theta. Four distributional-trace characterizations with direct links to their explicit constructions L5427–5462. The latter label aliases the phased curvature equation and trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#real-rotation-blocks
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#real-rotation-blocks@L5427-L5431
DISPOSITION: NODE defn:s_B_eq#rotation-blocks
REASON: Reviewed grouped inventory: First spectral facts and real rotation form. defn:s_B_eq#rotation-blocks.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#scalar-kernel-spectral-construction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#scalar-kernel-spectral-construction@L5432-L5443
DISPOSITION: NODE defn:s_B_eq#scalar-block-kernel
REASON: Reviewed grouped inventory: \(X^2\) diagonalization and \(S_X\) display. defn:s_B_eq#scalar-block-kernel.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#curvature-kernel-signed-blocks
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#curvature-kernel-signed-blocks@L5444-L5454
DISPOSITION: NODE def:YMpert-operators#curvature-block, defn:s_B_eq#curvature-block-diagonalization
REASON: Reviewed grouped inventory: Curvature matrix block form, signed eigenvectors and dimension count. def:YMpert-operators#curvature-block and defn:s_B_eq#curvature-block-diagonalization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#model-kernel-formulas-and-estimate
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#model-kernel-formulas-and-estimate@L5456-L5466
DISPOSITION: NODE defn:s_B_eq#curvature-mehler-formula, defn:s_B_eq#phased-curvature-mehler-formula, eq:mehler-phase-estimate
REASON: Reviewed grouped inventory: \(S_X^F\) exponential factorization, phase extension and eq:mehler-phase-estimate. defn:s_B_eq#curvature-mehler-formula, defn:s_B_eq#phased-curvature-mehler-formula, eq:mehler-phase-estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#model-growth-and-radial-equation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#model-growth-and-radial-equation@L5468-L5477
DISPOSITION: NODE remark:fs-X-F-radial-satisfies-L-X-F-equation
REASON: Retain the radial equality and PDE through the listed targets. The exponential-growth remark motivates the explicit model calculation used later and supplies no additional estimate to the signed decay proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#stationary-plane-identity
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#stationary-plane-identity@L5479-L5489
DISPOSITION: EXCLUDED
REASON: L5479 and L5563 explicitly identify the stationary exact-model branch as optional for later arguments. The perturbation estimate uses its own hypotheses and the individual radial–angular identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#ym-norm-and-zero-test
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#ym-norm-and-zero-test@L5493-L5511
DISPOSITION: NODE e:YMFnorm
REASON: Retain the Yang–Mills curvature norm definition. The zero test at L5511 is outside the selected proof route.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#near-ym-statement
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#near-ym-statement@L5513-L5523
DISPOSITION: NODE prop:qB-perturb-near-YM
REASON: Reviewed grouped inventory: prop:qB-perturb-near-YM and e:qB-perturb-near-YM_assumption. Proposition node, with named polynomial bound as local premise. main:prop-kernel-YM-connection is the earlier interface.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#near-ym-model-scale
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#near-ym-model-scale@L5525-L5543
DISPOSITION: EXCLUDED
REASON: The quantitative illustration at L5525–L5543 uses coarser N and logarithmic budgets. The decay proof uses the proposition with its own explicit model data at L12679–L12695 and prefactor bounds at L12732–L12741.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#conjugated-kernel-equation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#conjugated-kernel-equation@L5563-L5597
DISPOSITION: NODE lemma:pt-inverse-qB-equation#conjugation-calculus, lemma:pt-inverse-qB-equation
REASON: Reviewed grouped inventory: Recalled \(q_B\) equation, inverse/covariant differentiation, conjugation, lemma:pt-inverse-qB-equation. Lemma and #conjugation-calculus. Recalled \(q_B\) equation references existing kernel:def-kernels at L5588–5591.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#polar-hessian-and-trace
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#polar-hessian-and-trace@L5600-L5634
DISPOSITION: NODE eq:derivative-angular-angular, lemma:laplacian-polar-coord
REASON: Reviewed grouped inventory: lemma:laplacian-polar-coord, eq:laplacian-polar-coord, eq:derivative-angular-angular. Lemma, trace display alias for lemma, angular derivative calculation node.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#stationary-plane-transport-derivatives
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#stationary-plane-transport-derivatives@L5636-L5676
DISPOSITION: EXCLUDED
REASON: L5479 and L5563 explicitly identify the stationary exact-model branch as optional for later arguments. The perturbation estimate uses its own hypotheses and the individual radial–angular identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#radial-angular-curvature
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#radial-angular-curvature@L5678-L5681
DISPOSITION: NODE eq:curvature-radial-angular-calculation
REASON: Reviewed grouped inventory: eq:curvature-radial-angular-calculation. Identity node, shared with perturbative route.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#plane-cauchy-uniqueness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#plane-cauchy-uniqueness@L5684-L5698
DISPOSITION: EXCLUDED
REASON: L5479 and L5563 explicitly identify the stationary exact-model branch as optional for later arguments. The perturbation estimate uses its own hypotheses and the individual radial–angular identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:heat-parametrix#near-ym-localized-remainder
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#near-ym-localized-remainder@L5706-L5722
DISPOSITION: NODE prop:qB-perturb-near-YM#localized-remainder, eq:rB-F-equation, prop:qB-perturb-near-YM#zero-remainder-trace
REASON: Reviewed grouped inventory: Cutoff remainder definition, eq:rB-F-equation, initial trace implicit at use. prop:qB-perturb-near-YM#localized-remainder, eq:rB-F-equation and prop:qB-perturb-near-YM#zero-remainder-trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#transported-curvature-and-mixed-integrand
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#transported-curvature-and-mixed-integrand@L5724-L5766
DISPOSITION: NODE lemma:pt-curvature-commutator#mixed-curvature-integrand, lemma:pt-curvature-commutator
REASON: Reviewed grouped inventory: lemma:pt-curvature-commutator, eq:pt-curvature-commutator-gamma-t, eq:pt-F-commutation-estimate and eq:covd-pt-estimate, expansion of mixed components. Lemma with three output display aliases, and #mixed-curvature-integrand.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#basepoint-curvature-expansions
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#basepoint-curvature-expansions@L5768-L5791
DISPOSITION: NODE lemma:F-expansion-computation-errors
REASON: Reviewed grouped inventory: lemma:F-expansion-computation-errors, eq:F-radial-angular-expansion, eq:F-radial-radial-expansion and eq:F-radial-temporal-expansion. Lemma with three output display aliases.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#clean-perturbation-coefficients
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#clean-perturbation-coefficients@L5793-L5849
DISPOSITION: NODE eq:curvature-pt-commutation-clean, eq:pt-angular-derivative-estimate-clean, eq:pt-radial-derivative-estimate-clean, eq:pt-time-derivative-estimate-clean, lemma:YM-perturb-main-intermediate-estimate-clean
REASON: Reviewed grouped inventory: lemma:YM-perturb-main-intermediate-estimate-clean, eq:curvature-pt-commutation-clean, eq:pt-angular-derivative-estimate-clean, eq:pt-radial-derivative-estimate-clean and eq:pt-time-derivative-estimate-clean. Lemma and four labeled output nodes, with applications at L5813–5849.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#perturbative-hessian-and-trace
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#perturbative-hessian-and-trace@L5851-L5929
DISPOSITION: NODE lemma:YM-perturb-main-intermediate-estimate-clean#hessian-line-expansions, lemma:YM-perturb-main-intermediate-estimate-clean#angular-product-errors, eq:pt-hessian-angular-estimate-clean, eq:pt-hessian-radial-estimate-clean, eq:pt-laplacian-estimate-clean
REASON: Reviewed grouped inventory: Fixed direction Hessian integrals, angular \(R_1,R_2\) product error, radial product bound, eq:pt-hessian-angular-estimate-clean, eq:pt-hessian-radial-estimate-clean, eq:pt-laplacian-estimate-clean. Shared #hessian-line-expansions and #angular-product-errors under the clean intermediate lemma, and three labeled outputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#perturbation-flow-hypothesis
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#perturbation-flow-hypothesis@L5933-L5937
DISPOSITION: NODE lemma:pt-curvature-commutator, lemma:F-expansion-computation-errors, lemma:YM-perturb-main-intermediate-estimate-clean, prop:qB-perturb-near-YM
REASON: Reviewed grouped inventory: Which steps require the YM flow. Recorded as hypothesis scope in general coefficient estimates and the perturbation proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#near-ym-forcing-and-closure
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#near-ym-forcing-and-closure@L5939-L5978
DISPOSITION: NODE prop:qB-perturb-near-YM#forcing-coefficients, defn:s_B_eq#curvature-mehler-derivative, prop:qB-perturb-near-YM#annulus-forcing, prop:qB-perturb-near-YM#kernel-curvature-factor, prop:qB-perturb-near-YM#planar-duhamel, prop:qB-perturb-near-YM#phased-duhamel-and-gaussian-closure, prop:qB-perturb-near-YM
REASON: Reviewed grouped inventory: Decomposition \(R_1,\ldots,R_4\), annular bounds, phased Duhamel, kernel and polynomial smallness closure. prop:qB-perturb-near-YM#forcing-coefficients, defn:s_B_eq#curvature-mehler-derivative, prop:qB-perturb-near-YM#annulus-forcing, prop:qB-perturb-near-YM#kernel-curvature-factor, prop:qB-perturb-near-YM#planar-duhamel, prop:qB-perturb-near-YM#phased-duhamel-and-gaussian-closure and parent proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:section:schauder-and-commutator-estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:schauder-and-commutator-estimates@L6012-L6015
DISPOSITION: EXCLUDED
REASON: Reviewed grouped inventory: section:schauder-and-commutator-estimates and preview. Excluded as technical nodes. Section delimiter and dependency preview.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#covariant-duhamel-definitions
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#covariant-duhamel-definitions@L6017-L6031
DISPOSITION: NODE def:covariant-duhamel, def:covariant-duhamel#zero-data-equations
REASON: Reviewed grouped inventory: def:covariant-duhamel, two integral definitions and PDEs. Definition and #zero-data-equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#basic-covariant-schauder
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#basic-covariant-schauder@L6038-L6068
DISPOSITION: NODE lemma:covariant-schauder-estimates#output-derivatives, lemma:covariant-schauder-estimates#input-derivative, lemma:covariant-schauder-estimates
REASON: Reviewed grouped inventory: lemma:covariant-schauder-estimates, six active inequalities, Young and integration by parts. Lemma and its #output-derivatives and #input-derivative applications.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#higher-covariant-duhamel-statement
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#higher-covariant-duhamel-statement@L6070-L6094
DISPOSITION: NODE lemma:higher-regularity-covd-ibp#scalar-induction, lemma:higher-regularity-covd-ibp
REASON: Reviewed grouped inventory: lemma:higher-regularity-covd-ibp, \(N_k\) forcing norm and scalar analogue. Lemma and #scalar-induction, with \(N_k\) in both inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#weighted-pole-and-pointwise-conversion
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#weighted-pole-and-pointwise-conversion@L6095-L6104
DISPOSITION: NODE lemma:higher-regularity-covd-ibp#terminal-pole-admissibility, eq:higher-regularity-covd-ibp-intermediate, eq:higher-regularity-covd-ibp-inductive-assumption, lemma:higher-regularity-covd-ibp#pointwise-conversion
REASON: Reviewed grouped inventory: Pointwise reduction, eq:higher-regularity-covd-ibp-inductive-assumption and eq:higher-regularity-covd-ibp-intermediate. Two labeled nodes and lemma:higher-regularity-covd-ibp#terminal-pole-admissibility, with separate continuity bridge lemma:higher-regularity-covd-ibp#pointwise-conversion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#weighted-duhamel-induction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#weighted-duhamel-induction@L6106-L6143
DISPOSITION: NODE lemma:higher-regularity-covd-ibp#terminal-pole-admissibility, lemma:higher-regularity-covd-ibp#derivative-equation, lemma:higher-regularity-covd-ibp#weighted-induction-inequality, lemma:higher-regularity-covd-ibp#forcing-norm-reduction, lemma:higher-regularity-covd-ibp#commutator-norm-reduction
REASON: Reviewed grouped inventory: Schematic derivative equation, \(R\), weighted estimate and two norm reductions. #derivative-equation, #weighted-induction-inequality, #forcing-norm-reduction and #commutator-norm-reduction under the higher regularity lemma. The weighted application also uses its #terminal-pole-admissibility bridge at L6115–6128.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#inactive-tex-comments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#heat-parametrix#inactive-tex-comments@L4932-L6146
DISPOSITION: EXCLUDED
REASON: Reviewed grouped inventory: Inactive TeX comments, including alternative higher norms, terminal-time Mehler corollary, and Gaussian conditional moment draft. Excluded as source evidence. Comments do not supply theorem premises, routes or omitted proof steps. Precise source spans 4932–6146, especially 5042–5046,5138–5153,5503–5508,5545–5558,5980–6010.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:remark:curvature-as-operator-genV
KIND: display
SOURCE: Yang-Mills_Global.tex#remark:curvature-as-operator-genV@L4954-L4956
DISPOSITION: NODE section:parallel-transport-estimates#curvature-contractions
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:covd-parallel-transport
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:covd-parallel-transport@L4958-L4965
DISPOSITION: NODE lemma:covd-parallel-transport
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:pt-curvature-commutators
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:pt-curvature-commutators@L4992-L5006
DISPOSITION: EXCLUDED
REASON: The proof uses the individual equation or inequality recorded at its consumer. This record contains the encompassing lemma or remark.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:lemma:covd-parallel-transport-estimate
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:covd-parallel-transport-estimate@L5020-L5031
DISPOSITION: EXCLUDED
REASON: The proof uses the individual equation or inequality recorded at its consumer. This record contains the encompassing lemma or remark.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:eq:covd-parallel-transport-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covd-parallel-transport-estimate@L5021-L5023
DISPOSITION: NODE eq:covd-parallel-transport-estimate
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:time-derivative-parallel-transport-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:time-derivative-parallel-transport-estimate@L5021-L5024
DISPOSITION: NODE eq:time-derivative-parallel-transport-estimate
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:cov-laplacian-parallel-transport-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:cov-laplacian-parallel-transport-estimate@L5026-L5029
DISPOSITION: NODE eq:cov-laplacian-parallel-transport-estimate
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:covd-parallel-transport-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covd-parallel-transport-intermediate@L5033-L5039
DISPOSITION: NODE eq:covd-parallel-transport-intermediate
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:parallel-transport-approximate-semigroup
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:parallel-transport-approximate-semigroup@L5063-L5074
DISPOSITION: NODE lemma:parallel-transport-approximate-semigroup
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pt-approximate-semigroup-norm-assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-approximate-semigroup-norm-assumption@L5066-L5068
DISPOSITION: NODE lemma:parallel-transport-approximate-semigroup
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:parallel-transport-approximate-semigroup-intermediate-1
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:parallel-transport-approximate-semigroup-intermediate-1@L5099-L5100
DISPOSITION: NODE eq:parallel-transport-approximate-semigroup-intermediate-1
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:parallel-transport-approximate-semigroup-intermediate-2
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:parallel-transport-approximate-semigroup-intermediate-2@L5101-L5102
DISPOSITION: NODE eq:parallel-transport-approximate-semigroup-intermediate-2
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:parallel-transport-approximate-semigroup-intermediate-3
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:parallel-transport-approximate-semigroup-intermediate-3@L5103-L5104
DISPOSITION: NODE eq:parallel-transport-approximate-semigroup-intermediate-3
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:def:ptcutoff
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:ptcutoff@L5126-L5128
DISPOSITION: NODE def:ptcutoff
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:prop:pB-parametrix
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:pB-parametrix@L5132-L5154
DISPOSITION: NODE prop:pB-parametrix
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pB-parametrix-zeroth-order-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pB-parametrix-zeroth-order-estimate@L5133-L5145
DISPOSITION: NODE eq:pB-parametrix-zeroth-order-estimate
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pB-parametrix-first-order-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pB-parametrix-first-order-estimate@L5133-L5146
DISPOSITION: NODE eq:pB-parametrix-first-order-estimate
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:remark:pB-parametrix-higher-order-derivatives
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:pB-parametrix-higher-order-derivatives@L5155-L5157
DISPOSITION: EXCLUDED
REASON: A qualitative interpretation or explanatory limitation. The estimates use the explicit cutoff parametrix or Mehler calculation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:cor:pB-qB-parametrix
KIND: corollary
SOURCE: Yang-Mills_Global.tex#cor:pB-qB-parametrix@L5161-L5182
DISPOSITION: NODE cor:pB-qB-parametrix
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:Fnorm-more-stringent-assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Fnorm-more-stringent-assumption@L5163-L5165
DISPOSITION: NODE cor:pB-qB-parametrix
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pB-parametrix-t-s-power
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pB-parametrix-t-s-power@L5161-L5172
DISPOSITION: NODE eq:pB-parametrix-t-s-power
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:covd-pB-parametrix-t-s-power
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covd-pB-parametrix-t-s-power@L5161-L5173
DISPOSITION: NODE eq:covd-pB-parametrix-t-s-power
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:qB-parametrix-t-s-power
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:qB-parametrix-t-s-power@L5161-L5179
DISPOSITION: NODE eq:qB-parametrix-t-s-power
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pB-parametrix-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pB-parametrix-equation@L5212-L5215
DISPOSITION: NODE eq:pB-parametrix-equation
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:notation:polar-coord
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:polar-coord@L5345-L5354
DISPOSITION: NODE notation:polar-coord
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:mehler-kernel-formula
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:mehler-kernel-formula@L5356-L5361
DISPOSITION: NODE eq:mehler-kernel-formula
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:mehler-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:mehler-equation@L5363-L5366
DISPOSITION: NODE eq:mehler-equation
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:mehler-theta-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:mehler-theta-equation@L5374-L5377
DISPOSITION: NODE eq:mehler-theta-equation
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:def:YMpert-operators
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:YMpert-operators@L5380-L5392
DISPOSITION: NODE def:YMpert-operators
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:defn:s_B_eq
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:s_B_eq@L5403-L5424
DISPOSITION: NODE defn:s_B_eq
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:fs-B-F-theta
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:fs-B-F-theta@L5421-L5422
DISPOSITION: NODE defn:s_B_eq
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:mehler-phase-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:mehler-phase-estimate@L5463-L5466
DISPOSITION: NODE eq:mehler-phase-estimate
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:fq-B-exponential-growth
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:fq-B-exponential-growth@L5468-L5470
DISPOSITION: EXCLUDED
REASON: A qualitative interpretation or explanatory limitation. The estimates use the explicit cutoff parametrix or Mehler calculation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:remark:fs-X-F-radial-satisfies-L-X-F-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#remark:fs-X-F-radial-satisfies-L-X-F-equation@L5472-L5477
DISPOSITION: NODE remark:fs-X-F-radial-satisfies-L-X-F-equation
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:qB-YM-exact-formula
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:qB-YM-exact-formula@L5479-L5485
DISPOSITION: EXCLUDED
REASON: L5479 and L5563 explicitly identify the stationary exact-model branch as optional for later arguments. The perturbation estimate uses its own hypotheses and the individual radial–angular identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:e:YMFnorm
KIND: definition
SOURCE: Yang-Mills_Global.tex#e:YMFnorm@L5493-L5509
DISPOSITION: NODE e:YMFnorm
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:prop:qB-perturb-near-YM
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:qB-perturb-near-YM@L5513-L5523
DISPOSITION: NODE prop:qB-perturb-near-YM
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:e:qB-perturb-near-YM_assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#e:qB-perturb-near-YM_assumption@L5515-L5518
DISPOSITION: NODE prop:qB-perturb-near-YM
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:pt-inverse-qB-equation
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:pt-inverse-qB-equation@L5563-L5575
DISPOSITION: NODE lemma:pt-inverse-qB-equation
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:laplacian-polar-coord
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:laplacian-polar-coord@L5600-L5613
DISPOSITION: NODE lemma:laplacian-polar-coord
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:laplacian-polar-coord
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:laplacian-polar-coord@L5610-L5612
DISPOSITION: NODE lemma:laplacian-polar-coord
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:derivative-angular-angular
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:derivative-angular-angular@L5624-L5626
DISPOSITION: NODE eq:derivative-angular-angular
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:YM-connection-covd-pt
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:YM-connection-covd-pt@L5638-L5646
DISPOSITION: EXCLUDED
REASON: L5479 and L5563 explicitly identify the stationary exact-model branch as optional for later arguments. The perturbation estimate uses its own hypotheses and the individual radial–angular identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_coverage_review

ITEM: inv:eq:curvature-radial-angular-calculation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:curvature-radial-angular-calculation@L5678-L5681
DISPOSITION: NODE eq:curvature-radial-angular-calculation
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:rB-F-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:rB-F-equation@L5714-L5721
DISPOSITION: NODE eq:rB-F-equation
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:pt-curvature-commutator
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:pt-curvature-commutator@L5724-L5738
DISPOSITION: NODE lemma:pt-curvature-commutator
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pt-curvature-commutator-gamma-t
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-curvature-commutator-gamma-t@L5726-L5728
DISPOSITION: NODE lemma:pt-curvature-commutator
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pt-F-commutation-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-F-commutation-estimate@L5730-L5733
DISPOSITION: NODE lemma:pt-curvature-commutator
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:covd-pt-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covd-pt-estimate@L5734-L5736
DISPOSITION: NODE lemma:pt-curvature-commutator
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:F-expansion-computation-errors
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:F-expansion-computation-errors@L5768-L5776
DISPOSITION: NODE lemma:F-expansion-computation-errors
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:F-radial-angular-expansion
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:F-radial-angular-expansion@L5771-L5771
DISPOSITION: NODE lemma:F-expansion-computation-errors
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:F-radial-radial-expansion
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:F-radial-radial-expansion@L5772-L5772
DISPOSITION: NODE lemma:F-expansion-computation-errors
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:F-radial-temporal-expansion
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:F-radial-temporal-expansion@L5773-L5773
DISPOSITION: NODE lemma:F-expansion-computation-errors
REASON: Active source display or convention covered by the named enclosing statement, formula or definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:YM-perturb-main-intermediate-estimate-clean
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:YM-perturb-main-intermediate-estimate-clean@L5795-L5809
DISPOSITION: NODE lemma:YM-perturb-main-intermediate-estimate-clean
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:curvature-pt-commutation-clean
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:curvature-pt-commutation-clean@L5795-L5798
DISPOSITION: NODE eq:curvature-pt-commutation-clean
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pt-angular-derivative-estimate-clean
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-angular-derivative-estimate-clean@L5795-L5799
DISPOSITION: NODE eq:pt-angular-derivative-estimate-clean
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pt-radial-derivative-estimate-clean
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-radial-derivative-estimate-clean@L5795-L5800
DISPOSITION: NODE eq:pt-radial-derivative-estimate-clean
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pt-time-derivative-estimate-clean
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-time-derivative-estimate-clean@L5795-L5801
DISPOSITION: NODE eq:pt-time-derivative-estimate-clean
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pt-hessian-angular-estimate-clean
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-hessian-angular-estimate-clean@L5802-L5803
DISPOSITION: NODE eq:pt-hessian-angular-estimate-clean
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pt-hessian-radial-estimate-clean
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-hessian-radial-estimate-clean@L5804-L5805
DISPOSITION: NODE eq:pt-hessian-radial-estimate-clean
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:pt-laplacian-estimate-clean
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-laplacian-estimate-clean@L5806-L5807
DISPOSITION: NODE eq:pt-laplacian-estimate-clean
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:def:covariant-duhamel
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:covariant-duhamel@L6017-L6031
DISPOSITION: NODE def:covariant-duhamel
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:covariant-schauder-estimates
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:covariant-schauder-estimates@L6038-L6052
DISPOSITION: NODE lemma:covariant-schauder-estimates
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:lemma:higher-regularity-covd-ibp
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:higher-regularity-covd-ibp@L6070-L6094
DISPOSITION: NODE lemma:higher-regularity-covd-ibp
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:higher-regularity-covd-ibp-inductive-assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:higher-regularity-covd-ibp-inductive-assumption@L6097-L6099
DISPOSITION: NODE eq:higher-regularity-covd-ibp-inductive-assumption
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:eq:higher-regularity-covd-ibp-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:higher-regularity-covd-ibp-intermediate@L6100-L6104
DISPOSITION: NODE eq:higher-regularity-covd-ibp-intermediate
REASON: Active source label and its stated or reused mathematical content.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#BGV2004-context
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:heat-kernel-parametrix@L5123-L5123
DISPOSITION: EXCLUDED
REASON: BGV2004 is mentioned as related reading. The source gives a self-contained proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#unproved-plane-scalar-analogue
KIND: claim
SOURCE: Yang-Mills_Global.tex#lemma:qB-YM-exact-formula@L5487-L5489
DISPOSITION: EXCLUDED
REASON: The scalar planar analogue is mentioned without proof and is unused in the development.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#model-frequency-heuristic
KIND: claim
SOURCE: Yang-Mills_Global.tex#prop:qB-perturb-near-YM@L5530-L5530
DISPOSITION: EXCLUDED
REASON: The paper gives motivating frequency language without a quantitative localization assertion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:external:pullback-curvature-commutator
KIND: external
SOURCE: Yang-Mills_Global.tex#external:pullback-curvature-commutator@L4967-L4986
DISPOSITION: NODE external:pullback-curvature-commutator
REASON: External input used by the owned proof steps: Covariant coordinate commutator on a pullback connection.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:external:heat-kernel-calculus
KIND: external
SOURCE: Yang-Mills_Global.tex#external:heat-kernel-calculus@L5697-L5697
DISPOSITION: NODE external:heat-kernel-calculus
REASON: Admissible planar evolution and uniqueness used at L5697 and L5969. The applications separately carry the missing class and trace obligations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:external:young-convolution
KIND: external
SOURCE: Yang-Mills_Global.tex#external:young-convolution@L6061-L6067
DISPOSITION: NODE external:young-convolution
REASON: External input used by the owned proof steps: Young convolution inequality for the scalar kernel majorant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:external:skew-spectral-theorem
KIND: external
SOURCE: Yang-Mills_Global.tex#external:skew-spectral-theorem@L5430-L5431
DISPOSITION: NODE external:skew-spectral-theorem
REASON: External input used by the owned proof steps: Spectral decomposition of a finite-dimensional real skew operator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:pr:decay_mechanism_expectation#near-YM-replacement
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:decay_mechanism_expectation#near-YM-replacement@L12679-L12744
DISPOSITION: NODE pr:decay_mechanism_expectation#near-YM-replacement
REASON: Cross-slice consumer application traced as part of the reviewed packet: Near-Yang–Mills replacement in the decay quadratic form.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#scalar-gradient-import-statement
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:euclidean-heat-kernel-gradient-torus@L3522-L3527
DISPOSITION: NODE lemma:euclidean-heat-kernel-gradient-torus
REASON: Imported #59 prerequisite for the chart logarithmic-derivative bound, consumed at L5249–5255 and for the scalar derivative envelope at L5259. The statement owner is #59.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#scalar-gradient-import-periodization
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:euclidean-heat-kernel-gradient-torus#image-formula@L3528-L3537
DISPOSITION: NODE lemma:euclidean-heat-kernel-gradient-torus#image-formula
REASON: Reference-only coverage of the 2π-periodization and termwise scalar Gaussian differentiation in the required #59 proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#scalar-gradient-import-image-tail
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:euclidean-heat-kernel-gradient-torus#image-tail@L3539-L3548
DISPOSITION: NODE lemma:euclidean-heat-kernel-gradient-torus#image-tail
REASON: Reference-only coverage of the relative nonzero image estimate, scalar-torus lower comparison by the zero image, and summation of the tail in the required #59 proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:heat-parametrix#scalar-torus-laplacian-external
KIND: external
SOURCE: Yang-Mills_Global.tex#external:scalar-torus-heat-kernel-laplacian@L6127-L6128
DISPOSITION: NODE external:scalar-torus-heat-kernel-laplacian
REASON: Distinct spatial L¹ Laplacian bound used to control the third backward-kernel forcing term. The torus zeroth Gaussian, planar uniqueness and the §3.4 gradient ratio have their own records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: codex:/root/heat_parametrix_review

ITEM: inv:section:Littlewood--Paley
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7806-L7806
DISPOSITION: EXCLUDED
REASON: Subsection heading records the covered boundary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-nl-norm
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:def-nl-norm@L8344-L8357
DISPOSITION: NODE local:def-nl-norm
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-nl-norm-M
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-norm-M@L8344-L8351
DISPOSITION: NODE local:eq-nl-norm-M
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-nl-norm
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-norm@L8352-L8355
DISPOSITION: NODE local:eq-nl-norm
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8360-L8360
DISPOSITION: EXCLUDED
REASON: Section heading records the covered boundary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-lossfactor
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-lossfactor@L8362-L8375
DISPOSITION: NODE local:eq-lossfactor
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-covariant-Schauder
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-covariant-Schauder@L8379-L8396
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:local:eq-covariant-Schauder-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-covariant-Schauder-1@L8383-L8384
DISPOSITION: NODE local:eq-covariant-Schauder-1#both-kernels
REASON: The approved declaration with both kernel forms is a Section 7 proof root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/section7-schauder
REVIEWER: claude-opus:d1e208b6-5baa-4099-bd90-a8d743086f08

ITEM: inv:local:eq-covariant-Schauder-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-covariant-Schauder-2@L8385-L8386
DISPOSITION: NODE local:eq-covariant-Schauder-2, local:eq-covariant-Schauder-2#both-kernels
REASON: The specialized proof route and the approved declaration with both kernels are indexed here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/section7-schauder
REVIEWER: claude-opus:d1e208b6-5baa-4099-bd90-a8d743086f08

ITEM: inv:local:eq-covariant-Schauder-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-covariant-Schauder-3@L8388-L8390
DISPOSITION: NODE local:eq-covariant-Schauder-3#both-kernels
REASON: The approved declaration with both kernel forms is a Section 7 proof root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/section7-schauder
REVIEWER: claude-opus:d1e208b6-5baa-4099-bd90-a8d743086f08

ITEM: inv:local:eq-covariant-Schauder-4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-covariant-Schauder-4@L8392-L8394
DISPOSITION: NODE local:eq-covariant-Schauder-4#both-kernels
REASON: The approved declaration with both kernel forms is a Section 7 proof root.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/section7-schauder
REVIEWER: claude-opus:d1e208b6-5baa-4099-bd90-a8d743086f08

ITEM: inv:local:rem-Schauder-Duh-without-F
KIND: claim
SOURCE: Yang-Mills_Global.tex#local:rem-Schauder-Duh-without-F@L8402-L8404
DISPOSITION: NODE local:lem-covariant-Schauder#curvature-free
REASON: The remark asserts the p-kernel variants and licenses the operator replacement in their forcing norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:local:def-nl-norm#curvature-free-carrier
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:rem-Schauder-Duh-without-F@L8402-L8404
DISPOSITION: NODE local:def-nl-norm#curvature-free-carrier
REASON: Records the carrier question for the p pairing and weighted output norm under the operator replacement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-nl-norm-M#curvature-free
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:rem-Schauder-Duh-without-F@L8402-L8404
DISPOSITION: NODE local:eq-nl-norm-M#curvature-free
REASON: The operator replacement at L8403 transports the shift and weight formula at L8350 to D_{Y,B,N}.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-weighted-covariant-Schauder-2#curvature-free-per-m
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-covariant-Schauder-2@L8627-L8630
DISPOSITION: NODE local:eq-weighted-covariant-Schauder-2#curvature-free-per-m
REASON: Records the curvature-free estimate for a single admissible m using the transported time-partition bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-weighted-covariant-Schauder-1#curvature-free-m0
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-covariant-Schauder-1@L8625-L8626
DISPOSITION: NODE local:eq-weighted-covariant-Schauder-1#curvature-free-m0
REASON: Records the zeroth-input-order, supremum-time specialization used by the deterministic Higgs estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:curvature-pointwise-in-time-bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:curvature-pointwise-in-time-bound@L8414-L8419
DISPOSITION: NODE lemma:curvature-pointwise-in-time-bound
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:dagger-laplacian-adjoint-relation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:dagger-laplacian-adjoint-relation@L8434-L8437
DISPOSITION: NODE eq:dagger-laplacian-adjoint-relation
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8440-L8460
DISPOSITION: NODE lemma:qB-mixed-all-derivatives
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:qB-mixed-no-s
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:qB-mixed-no-s@L8441-L8449
DISPOSITION: NODE eq:qB-mixed-no-s
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:qB-mixed-with-s
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:qB-mixed-with-s@L8451-L8458
DISPOSITION: NODE eq:qB-mixed-with-s
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-variant-CS-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-variant-CS-1@L8535-L8539
DISPOSITION: NODE local:eq-variant-CS-1
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:schauder-estimate-duhamel-expression-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:schauder-estimate-duhamel-expression-intermediate@L8541-L8546
DISPOSITION: NODE eq:schauder-estimate-duhamel-expression-intermediate
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-covariant-Schauder-Phi-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-covariant-Schauder-Phi-bound@L8561-L8568
DISPOSITION: NODE local:eq-covariant-Schauder-Phi-bound
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-covariant-Schauder-intermediate-decomposed
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-covariant-Schauder-intermediate-decomposed@L8570-L8577
DISPOSITION: NODE local:eq-covariant-Schauder-intermediate-decomposed
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:prop-weighted-covariant-Schauder
KIND: proposition
SOURCE: Yang-Mills_Global.tex#local:prop-weighted-covariant-Schauder@L8617-L8643
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:local:eq-weighted-covariant-Schauder-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-covariant-Schauder-1@L8625-L8626
DISPOSITION: NODE local:eq-weighted-covariant-Schauder-1, local:eq-weighted-covariant-Schauder-1#both-kernels
REASON: The specialized proof route and the approved declaration with both kernels are indexed here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/section7-schauder
REVIEWER: claude-opus:d1e208b6-5baa-4099-bd90-a8d743086f08

ITEM: inv:local:eq-weighted-covariant-Schauder-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-covariant-Schauder-2@L8627-L8630
DISPOSITION: NODE local:eq-weighted-covariant-Schauder-2#per-m, local:eq-weighted-covariant-Schauder-2#both-kernels
REASON: The specialized proof route and the approved declaration with both kernels are indexed here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/section7-schauder
REVIEWER: claude-opus:d1e208b6-5baa-4099-bd90-a8d743086f08

ITEM: inv:local:eq-weighted-covariant-Schauder-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-covariant-Schauder-3@L8634-L8636
DISPOSITION: NODE local:eq-weighted-covariant-Schauder-3, local:eq-weighted-covariant-Schauder-3#both-kernels
REASON: The specialized proof route and the approved declaration with both kernels are indexed here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/section7-schauder
REVIEWER: claude-opus:d1e208b6-5baa-4099-bd90-a8d743086f08

ITEM: inv:local:eq-weighted-covariant-Schauder-4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-covariant-Schauder-4@L8637-L8641
DISPOSITION: NODE local:eq-weighted-covariant-Schauder-4, local:eq-weighted-covariant-Schauder-4#both-kernels
REASON: The specialized proof route and the approved declaration with both kernels are indexed here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/section7-schauder
REVIEWER: claude-opus:d1e208b6-5baa-4099-bd90-a8d743086f08

ITEM: inv:local:eq-weighted-Schauder-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-Schauder-p1@L8652-L8657
DISPOSITION: NODE local:eq-weighted-Schauder-p1
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-weighted-Schauder-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-Schauder-p2@L8659-L8665
DISPOSITION: NODE local:eq-weighted-Schauder-p2
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-weighted-Schauder-p3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-Schauder-p3@L8667-L8674
DISPOSITION: NODE local:eq-weighted-Schauder-p3
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-linear-evolution-sol
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-linear-evolution-sol@L8691-L8700
DISPOSITION: NODE local:lem-linear-evolution-sol
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-linear-evolution-sol-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-linear-evolution-sol-1@L8692-L8695
DISPOSITION: NODE local:eq-linear-evolution-sol-1
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-linear-evolution-sol-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-linear-evolution-sol-2@L8696-L8699
DISPOSITION: NODE local:eq-linear-evolution-sol-2
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-linear-evolution-sol-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-linear-evolution-sol-p1@L8703-L8708
DISPOSITION: NODE local:eq-linear-evolution-sol-p1
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-integral
KIND: lemma
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-integral@L8736-L8742
DISPOSITION: NODE kernel:lem-commutator-integral
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:eq-prelim-estimate-weights
KIND: display
SOURCE: Yang-Mills_Global.tex#kernel:eq-prelim-estimate-weights@L8752-L8755
DISPOSITION: NODE kernel:eq-prelim-estimate-weights
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:commutator-intermediate-psi-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:commutator-intermediate-psi-bound@L8757-L8759
DISPOSITION: NODE eq:commutator-intermediate-psi-bound
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:commutator-intermediate-covd-psi-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:commutator-intermediate-covd-psi-bound@L8760-L8761
DISPOSITION: NODE eq:commutator-intermediate-covd-psi-bound
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-derivative
KIND: lemma
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-derivative@L8793-L8798
DISPOSITION: NODE kernel:lem-commutator-derivative
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:duhamel-derivative-commutator-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:duhamel-derivative-commutator-intermediate@L8820-L8822
DISPOSITION: NODE eq:duhamel-derivative-commutator-intermediate
REASON: The labelled result or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-nl-norm#carrier
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-nl-norm@L8344-L8356
DISPOSITION: NODE local:def-nl-norm#carrier
REASON: The unresolved domain or proof bridge is recorded explicitly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:curvature-pointwise-in-time-bound#zero-order
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:curvature-pointwise-in-time-bound@L8421-L8424
DISPOSITION: NODE lemma:curvature-pointwise-in-time-bound#zero-order
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:curvature-pointwise-in-time-bound#positive-order
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:curvature-pointwise-in-time-bound@L8425-L8431
DISPOSITION: NODE lemma:curvature-pointwise-in-time-bound#positive-order
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#output-expansion
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8462-L8476
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#output-expansion
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#lag-scale
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8477-L8498
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#lag-scale
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#backward
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8498-L8507
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#backward
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#backward-right-action-commutator
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8508-L8512
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#backward-right-action-commutator
REASON: The unresolved domain or proof bridge is recorded explicitly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#source-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8513-L8513
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#source-derivative
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#initial-source-endpoint
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8441-L8459
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#initial-source-endpoint
REASON: The unresolved domain or proof bridge is recorded explicitly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#cutoff-uniformity
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8459-L8459
DISPOSITION: EXCLUDED
REASON: The question concerns uniformity in the full profile class beyond the bounded derivative orders. The used finite-order kernel estimates keep their exact cutoff conditions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:lemma:qB-mixed-all-derivatives#cutoff
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8459-L8459
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#cutoff
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:ext:torus-gaussian-norm
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:torus-gaussian-norm@L8547-L8554
DISPOSITION: NODE ext:torus-gaussian-norm
REASON: The analytic input is recorded at a direct source use.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:ext:spatial-holder-young
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:spatial-holder-young@L8547-L8554
DISPOSITION: NODE ext:spatial-holder-young
REASON: The analytic input is recorded at a direct source use.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:ext:primitive-extension
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:primitive-extension@L8557-L8560
DISPOSITION: NODE ext:primitive-extension
REASON: The analytic input is recorded at a direct source use.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:ext:temporal-Littlewood-Paley
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:temporal-Littlewood-Paley@L8561-L8568
DISPOSITION: NODE ext:temporal-Littlewood-Paley
REASON: The analytic input is recorded at a direct source use.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-covariant-Schauder#primitive-extension
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-covariant-Schauder@L8557-L8560
DISPOSITION: NODE local:lem-covariant-Schauder#primitive-extension
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-covariant-Schauder#temporal-rhs-majorant
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-covariant-Schauder@L8577-L8610
DISPOSITION: NODE local:lem-covariant-Schauder#temporal-rhs-majorant
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-covariant-Schauder-intermediate-decomposed#rough-time-ibp
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-covariant-Schauder-intermediate-decomposed@L8573-L8577
DISPOSITION: NODE local:eq-covariant-Schauder-intermediate-decomposed#rough-time-ibp
REASON: The unresolved domain or proof bridge is recorded explicitly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-covariant-Schauder#negative-time-lhs-bound
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-covariant-Schauder@L8611-L8611
DISPOSITION: NODE local:lem-covariant-Schauder#negative-time-lhs-bound
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-covariant-Schauder#components
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-covariant-Schauder@L8406-L8410
DISPOSITION: NODE local:lem-covariant-Schauder#components
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-weighted-covariant-Schauder-2#empty-maximum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-covariant-Schauder-2@L8627-L8630
DISPOSITION: EXCLUDED
REASON: The literal maximum may be empty at the printed boundary. Every consumer uses an admissible per-order estimate, so the empty-maximum convention is outside the selected root proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-weighted-Schauder-p1#time-support
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-Schauder-p1@L8667-L8667
DISPOSITION: NODE local:eq-weighted-Schauder-p1#time-support
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:prop-weighted-covariant-Schauder#sum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-weighted-covariant-Schauder@L8675-L8685
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#sum
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:prop-weighted-covariant-Schauder#reduction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-weighted-covariant-Schauder@L8649-L8650
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#reduction
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:ext:heat-evolution-composition
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:heat-evolution-composition@L8717-L8722
DISPOSITION: NODE ext:heat-evolution-composition
REASON: The analytic input is recorded at a direct source use.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-linear-evolution-sol#support-and-kernel
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-linear-evolution-sol@L8710-L8717
DISPOSITION: NODE local:lem-linear-evolution-sol#support-and-kernel
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-linear-evolution-sol#rough-data-pairing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-linear-evolution-sol@L8717-L8731
DISPOSITION: NODE local:lem-linear-evolution-sol#rough-data-pairing
REASON: The unresolved domain or proof bridge is recorded explicitly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-linear-evolution-sol#semigroup-and-rough-data
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-linear-evolution-sol@L8717-L8731
DISPOSITION: NODE local:lem-linear-evolution-sol#semigroup-and-rough-data
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:ext:forced-heat-uniqueness
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:forced-heat-uniqueness@L8770-L8772
DISPOSITION: NODE ext:forced-heat-uniqueness
REASON: The analytic input is recorded at a direct source use.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-integral#frozen-endpoint
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-integral@L8744-L8752
DISPOSITION: NODE kernel:lem-commutator-integral#frozen-endpoint
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-integral#forced-commutator
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-integral@L8763-L8772
DISPOSITION: NODE kernel:lem-commutator-integral#forced-commutator
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-integral#conclude
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-integral@L8773-L8789
DISPOSITION: NODE kernel:lem-commutator-integral#conclude
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-derivative#frozen-endpoint-and-equation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-derivative@L8800-L8812
DISPOSITION: NODE kernel:lem-commutator-derivative#frozen-endpoint-and-equation
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-derivative#weighted-gradient
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-derivative@L8823-L8838
DISPOSITION: NODE kernel:lem-commutator-derivative#weighted-gradient
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-derivative#weighted-source
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-derivative@L8813-L8823
DISPOSITION: NODE kernel:lem-commutator-derivative#weighted-source
REASON: The unlabelled formula, reusable estimate or proof step has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-sol-different-regularities-weights#proof-completion
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-sol-different-regularities-weights@L8336-L8338
DISPOSITION: NODE local:lem-sol-different-regularities-weights
REASON: Concludes the weighted comparison using the nonpositive exponent and lower dyadic scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-nl-norm#motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-nl-norm@L8342-L8343
DISPOSITION: EXCLUDED
REASON: Introduces where the forcing norms are applied, without using proof results.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-nl-norm#components-and-abbreviation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-nl-norm@L8356-L8358
DISPOSITION: NODE local:def-nl-norm, local:eq-nl-norm
REASON: The zero-weight abbreviation, embeddings and shared forcing field complete the definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: NODE local:eq-lossfactor
REASON: Introduces the purpose of the estimates and directly fixes the three sources of C₀.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-covariant-Schauder#proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-covariant-Schauder@L8518-L8612
DISPOSITION: NODE eq:schauder-estimate-duhamel-expression-intermediate, local:eq-variant-CS-1, local:lem-covariant-Schauder#temporal-rhs-majorant, local:lem-covariant-Schauder#negative-time-lhs-bound
REASON: Unweighted estimates proceed through independent spatial integration, a temporal series majorant, and the final estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:local:lem-covariant-Schauder#specialization-remark
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-covariant-Schauder@L8398-L8400
DISPOSITION: NODE local:eq-covariant-Schauder-2
REASON: Explains the formal (β,r)=(0,∞) specialization; both proofs consume the more general sup-time variant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:lemma:curvature-pointwise-in-time-bound#display
KIND: display
SOURCE: Yang-Mills_Global.tex#lemma:curvature-pointwise-in-time-bound@L8416-L8418
DISPOSITION: NODE lemma:curvature-pointwise-in-time-bound
REASON: The unlabelled estimate is the source theorem's conclusion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#decorations
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8459-L8459
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#cutoff, eq:qB-mixed-no-s#localized, eq:qB-mixed-with-s#localized, eq:qB-mixed-no-s#mollified, eq:qB-mixed-with-s#mollified, eq:pB-mixed-no-s#localized, eq:pB-mixed-with-s#localized, eq:pB-mixed-no-s#mollified, eq:pB-mixed-with-s#mollified
REASON: The claimed cutoff consequences are recorded by kernel and derivative type. The class-wide all-order uniformity interpretation is conditional.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:local:prop-weighted-covariant-Schauder#proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-weighted-covariant-Schauder@L8648-L8686
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#reduction, local:eq-weighted-Schauder-p1, local:eq-weighted-Schauder-p2, local:eq-weighted-Schauder-p3, local:prop-weighted-covariant-Schauder#sum
REASON: Reductions and time-localized proof of the main weighted estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:prop-weighted-covariant-Schauder#weight-comparison
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-weighted-covariant-Schauder@L8645-L8646
DISPOSITION: EXCLUDED
REASON: When the output weight is at least the input weight, the N_lo factor in the maximum is dispensable by N≥N_lo.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-linear-evolution-sol#proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-linear-evolution-sol@L8702-L8732
DISPOSITION: NODE local:eq-linear-evolution-sol-p1, local:lem-linear-evolution-sol#support-and-kernel, local:lem-linear-evolution-sol#semigroup-and-rough-data
REASON: Shared cutoff support comparison then separately conditioned smooth and rough estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-integral#statement-display
KIND: display
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-integral@L8738-L8741
DISPOSITION: NODE kernel:lem-commutator-integral
REASON: Unlabelled inequality is the full integral commutator conclusion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-integral#proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-integral@L8743-L8790
DISPOSITION: NODE kernel:lem-commutator-integral#frozen-endpoint, kernel:eq-prelim-estimate-weights, eq:commutator-intermediate-psi-bound, eq:commutator-intermediate-covd-psi-bound, kernel:lem-commutator-integral#forced-commutator, kernel:lem-commutator-integral#conclude
REASON: Freeze, cancel common forcing, and control the two remaining forcing terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-derivative#statement-display
KIND: display
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-derivative@L8795-L8797
DISPOSITION: NODE kernel:lem-commutator-derivative
REASON: Unlabelled inequality is the full curvature-free derivative commutator conclusion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:kernel:lem-commutator-derivative#proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#kernel:lem-commutator-derivative@L8799-L8839
DISPOSITION: NODE kernel:lem-commutator-derivative#frozen-endpoint-and-equation, kernel:lem-commutator-derivative#weighted-gradient, kernel:lem-commutator-derivative#weighted-source
REASON: The frozen commutator equation and the weighted gradient control the curvature source.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-Xwhite-K-final-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8342-L8342
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-y-final-new-last-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8342-L8342
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-nl-norm-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8358-L8358
DISPOSITION: NODE local:eq-nl-norm
REASON: Explains that the supremum tests the same forcing field at every scale, as already specified by the definition. There is no self-edge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-Xwhite-K-final-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8358-L8358
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-y-final-new-last-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8358-L8358
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:def-solution-space-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:def-nl-norm-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-section:lwp-nonlinear-estimate-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-section:local-paracontrolled-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-prop:pB-ptwise-bounds-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-prop:qB-ptwise-bds-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: NODE local:eq-lossfactor
REASON: The reference to prop:qB-ptwise-bds is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-prop:qB-mixed-derivatives-ptwise-bounds-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:higher-regularity-abstract-small-Lt1-Lxinfty-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: NODE local:eq-lossfactor
REASON: The reference to lemma:higher-regularity-abstract-small-Lt1-Lxinfty is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-prop:qB-ptwise-bds-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: NODE local:eq-lossfactor
REASON: The reference to prop:qB-ptwise-bds is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-prop:covariant-heat-equation-with-curvature-higher-regularity-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8362-L8362
DISPOSITION: NODE local:eq-lossfactor
REASON: The reference to prop:covariant-heat-equation-with-curvature-higher-regularity is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-notation:gronwall-loss-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8367-L8367
DISPOSITION: NODE local:eq-lossfactor
REASON: The reference to notation:gronwall-loss is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-notation:gronwall-loss-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8375-L8375
DISPOSITION: NODE local:eq-lossfactor
REASON: The reference to notation:gronwall-loss is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:lem-covariant-Schauder-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8377-L8377
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:prop-weighted-covariant-Schauder-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8377-L8377
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8399-L8399
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8399-L8399
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8399-L8399
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8403-L8403
DISPOSITION: NODE local:lem-covariant-Schauder#curvature-free
REASON: Identifies the first estimate in the unweighted range transported to p.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-4-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8403-L8403
DISPOSITION: NODE local:lem-covariant-Schauder#curvature-free
REASON: Identifies the last estimate in the unweighted range transported to p.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:def-nl-norm-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8403-L8403
DISPOSITION: NODE local:lem-covariant-Schauder#curvature-free
REASON: The reference to local:def-nl-norm is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-1-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8403-L8403
DISPOSITION: NODE local:lem-covariant-Schauder#curvature-free
REASON: Identifies the first proof of the unweighted range whose argument is instantiated using the p kernel.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-4-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8403-L8403
DISPOSITION: NODE local:lem-covariant-Schauder#curvature-free
REASON: Identifies the last proof of the unweighted range whose argument is instantiated using the p kernel.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:prop-weighted-covariant-Schauder-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8403-L8403
DISPOSITION: EXCLUDED
REASON: The used curvature-free weighted operator bounds are represented by the corresponding order-specific projections.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:lem-covariant-Schauder-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8409-L8409
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-section:local-paraproduct-estimates-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8409-L8409
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:lem-covariant-Schauder-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8412-L8412
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:curvature-pointwise-in-time-bound-Fnorm-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8421-L8421
DISPOSITION: NODE lemma:curvature-pointwise-in-time-bound#zero-order
REASON: The reference to eq:curvature-pointwise-in-time-bound-Fnorm is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:higher-order-pB-ptwise-bd-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8425-L8425
DISPOSITION: NODE lemma:curvature-pointwise-in-time-bound#positive-order
REASON: The reference to eq:higher-order-pB-ptwise-bd is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:curvature-equation-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8425-L8425
DISPOSITION: NODE lemma:curvature-pointwise-in-time-bound#positive-order
REASON: The reference to lemma:curvature-equation is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:notation-omit-B-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8434-L8434
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-notation:dagger-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8434-L8434
DISPOSITION: NODE eq:dagger-laplacian-adjoint-relation
REASON: The reference to notation:dagger is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:qB-mixed-no-s-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8462-L8462
DISPOSITION: NODE lemma:qB-mixed-all-derivatives
REASON: The reference to eq:qB-mixed-no-s is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-prelim:lem-space-time-derivatives-covariant-heat-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8462-L8462
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#output-expansion
REASON: The reference to prelim:lem-space-time-derivatives-covariant-heat is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-prop:qB-mixed-derivatives-ptwise-bounds-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8477-L8477
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#lag-scale
REASON: The reference to prop:qB-mixed-derivatives-ptwise-bounds is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:curvature-pointwise-in-time-bound-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8477-L8477
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#lag-scale
REASON: The reference to lemma:curvature-pointwise-in-time-bound is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:qB-mixed-no-s-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8498-L8498
DISPOSITION: NODE lemma:qB-mixed-all-derivatives
REASON: The reference to eq:qB-mixed-no-s is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:qB-mixed-with-s-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8498-L8498
DISPOSITION: NODE lemma:qB-mixed-all-derivatives
REASON: The reference to eq:qB-mixed-with-s is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:adjoints-backwards-heat-equations-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8498-L8498
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#backward
REASON: The reference to lemma:adjoints-backwards-heat-equations is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:dagger-laplacian-adjoint-relation-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8498-L8498
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#backward
REASON: The reference to eq:dagger-laplacian-adjoint-relation is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-remark:higher-derivatives-equation-with-ad-F-term-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8508-L8508
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#backward-right-action-commutator
REASON: The reference to remark:higher-derivatives-equation-with-ad-F-term is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:qB-mixed-with-s-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8513-L8513
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#source-derivative
REASON: Names the source-time estimate being completed. The preceding expression and the no-source-time bound supply its proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:curvature-pointwise-in-time-bound-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8513-L8513
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#source-derivative
REASON: The reference to lemma:curvature-pointwise-in-time-bound is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:qB-mixed-no-s-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8513-L8513
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#source-derivative
REASON: The proof applies the finite-domain no-source-time bound at the higher source spatial orders to estimate the source-time derivative for s>0.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-qB-eps-N-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8513-L8513
DISPOSITION: NODE eq:qB-mixed-no-s#mollified, eq:qB-mixed-with-s#mollified
REASON: Identifies the mollified kernel in the cutoff product rule for the two separate derivative bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-qB-N-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8513-L8513
DISPOSITION: NODE eq:qB-mixed-no-s#localized, eq:qB-mixed-with-s#localized
REASON: Identifies the lag-localized kernel in the cutoff product rule for the two separate derivative bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:qB-mixed-all-derivatives-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8516-L8516
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:lem-covariant-Schauder-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8518-L8518
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-3-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8519-L8519
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-4-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8519-L8519
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-1-5
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8519-L8519
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-prelim:lem-equivariant-product-rule-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8519-L8519
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-3-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8519-L8519
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-4-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8526-L8526
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-1-6
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8535-L8535
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-2-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8540-L8540
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:qB-mixed-all-derivatives-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8547-L8547
DISPOSITION: NODE local:eq-variant-CS-1
REASON: The reference to lemma:qB-mixed-all-derivatives is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:schauder-estimate-duhamel-expression-intermediate-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8549-L8549
DISPOSITION: NODE local:eq-variant-CS-1
REASON: The reference to eq:schauder-estimate-duhamel-expression-intermediate is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-variant-CS-1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8555-L8555
DISPOSITION: NODE local:eq-variant-CS-1
REASON: At L8555 the citation names the just-proved display, then L8557 uses it for the β=0 Schauder case.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-2-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8557-L8557
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-variant-CS-1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8557-L8557
DISPOSITION: NODE local:eq-covariant-Schauder-2
REASON: The preceding sup-time estimate proves the β=0 branch before the paper starts the negative-time argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-def:temporal-regularity-space-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8557-L8557
DISPOSITION: NODE local:lem-covariant-Schauder#primitive-extension
REASON: The reference to def:temporal-regularity-space is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:schauder-estimate-duhamel-expression-intermediate-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8569-L8569
DISPOSITION: NODE local:eq-covariant-Schauder-intermediate-decomposed
REASON: The reference to eq:schauder-estimate-duhamel-expression-intermediate is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-intermediate-decomposed-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8577-L8577
DISPOSITION: NODE local:eq-covariant-Schauder-intermediate-decomposed
REASON: The reference to local:eq-covariant-Schauder-intermediate-decomposed is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-Phi-bound-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8577-L8577
DISPOSITION: NODE local:lem-covariant-Schauder#temporal-rhs-majorant, local:eq-covariant-Schauder-intermediate-decomposed#rough-time-ibp, local:eq-covariant-Schauder-intermediate-decomposed
REASON: The reference to local:eq-covariant-Schauder-Phi-bound is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-intermediate-decomposed-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8577-L8577
DISPOSITION: NODE local:eq-covariant-Schauder-intermediate-decomposed
REASON: The reference to local:eq-covariant-Schauder-intermediate-decomposed is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:qB-mixed-all-derivatives-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8585-L8585
DISPOSITION: NODE local:lem-covariant-Schauder#temporal-rhs-majorant
REASON: The reference to lemma:qB-mixed-all-derivatives is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:lem-covariant-Schauder-5
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8615-L8615
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:prop-weighted-covariant-Schauder-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8645-L8645
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:lem-covariant-Schauder-6
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8649-L8649
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-covariant-Schauder-3-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8649-L8649
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-covariant-Schauder-4-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8649-L8649
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-covariant-Schauder-1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8649-L8649
DISPOSITION: NODE local:eq-weighted-covariant-Schauder-3, local:eq-weighted-covariant-Schauder-4
REASON: The reference to local:eq-weighted-covariant-Schauder-1 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-covariant-Schauder-1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8649-L8649
DISPOSITION: NODE local:eq-weighted-covariant-Schauder-1
REASON: The second occurrence at L8649 starts the specialization of this displayed estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-covariant-Schauder-2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8650-L8650
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#reduction, local:eq-weighted-covariant-Schauder-1
REASON: The reference to local:eq-weighted-covariant-Schauder-2 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-covariant-Schauder-2-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8650-L8650
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#reduction, local:eq-weighted-covariant-Schauder-1
REASON: The reference to local:eq-weighted-covariant-Schauder-2 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-covariant-Schauder-2-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8652-L8652
DISPOSITION: EXCLUDED
REASON: The local proof uses the exact weighted or unweighted estimate recorded at the use site. This compilation or derivative variant supplies no further premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-2-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8652-L8652
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-Schauder-p1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8667-L8667
DISPOSITION: NODE local:eq-weighted-Schauder-p1#time-support
REASON: The reference to local:eq-weighted-Schauder-p1 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-prelim:lem-time-localization-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8667-L8667
DISPOSITION: NODE local:eq-weighted-Schauder-p3
REASON: The reference to prelim:lem-time-localization is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-covariant-Schauder-2-5
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8667-L8667
DISPOSITION: NODE local:eq-weighted-Schauder-p3
REASON: The reference to local:eq-covariant-Schauder-2 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-Schauder-p3-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8676-L8676
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#sum
REASON: The reference to local:eq-weighted-Schauder-p3 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-Schauder-p2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8676-L8676
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#sum
REASON: The reference to local:eq-weighted-Schauder-p2 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-Schauder-p3-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8676-L8676
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#sum
REASON: The reference to local:eq-weighted-Schauder-p3 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-weighted-Schauder-p2-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8680-L8680
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#sum
REASON: The reference to local:eq-weighted-Schauder-p2 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:prop-higgsdet-sdet-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8689-L8689
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-e:small_constants-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8692-L8692
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-linear-evolution-sol-1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8703-L8703
DISPOSITION: NODE local:eq-linear-evolution-sol-1
REASON: The reference to local:eq-linear-evolution-sol-1 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-linear-evolution-sol-2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8703-L8703
DISPOSITION: NODE local:eq-linear-evolution-sol-2
REASON: The reference to local:eq-linear-evolution-sol-2 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-local:def-solution-space-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8703-L8703
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-linear-evolution-sol-1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8710-L8710
DISPOSITION: NODE local:eq-linear-evolution-sol-1
REASON: Names the first alternative, which shares the preceding support-to-norm comparison with the other branch.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-linear-evolution-sol-2-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8710-L8710
DISPOSITION: NODE local:eq-linear-evolution-sol-2
REASON: Names the second alternative, which shares the preceding support-to-norm comparison with the other branch.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-linear-evolution-sol-1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8710-L8710
DISPOSITION: NODE local:lem-linear-evolution-sol#support-and-kernel
REASON: Introduces the proof of the first alternative using the finite localized initial-time kernel bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:qB-mixed-all-derivatives-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8710-L8710
DISPOSITION: NODE local:lem-linear-evolution-sol#support-and-kernel
REASON: The reference to lemma:qB-mixed-all-derivatives is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-linear-evolution-sol-1-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8717-L8717
DISPOSITION: NODE local:lem-linear-evolution-sol#support-and-kernel
REASON: Closes the first alternative after converting the nonpositive power of N into a power of T.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-linear-evolution-sol-2-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8717-L8717
DISPOSITION: NODE local:lem-linear-evolution-sol#semigroup-and-rough-data
REASON: Starts the second alternative through composition at t′ and the covariant Hölder datum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:qB-mixed-all-derivatives-5
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8731-L8731
DISPOSITION: NODE local:lem-linear-evolution-sol#semigroup-and-rough-data
REASON: The reference to lemma:qB-mixed-all-derivatives is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-defn:covariant_Holder-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8731-L8731
DISPOSITION: NODE local:lem-linear-evolution-sol#rough-data-pairing, local:lem-linear-evolution-sol#semigroup-and-rough-data
REASON: The reference to defn:covariant_Holder is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-linear-evolution-sol-p1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8731-L8731
DISPOSITION: NODE local:lem-linear-evolution-sol#semigroup-and-rough-data, local:eq-linear-evolution-sol-2
REASON: The reference to local:eq-linear-evolution-sol-p1 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-linear-evolution-sol-2-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8731-L8731
DISPOSITION: NODE local:lem-linear-evolution-sol
REASON: The reference to local:eq-linear-evolution-sol-2 is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-section:local-paracontrolled-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8734-L8734
DISPOSITION: EXCLUDED
REASON: Contextual reference, statement illustration, or pointer to a later application; direct proof uses are inventoried at their consumer records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:covariant-schauder-estimates-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8757-L8757
DISPOSITION: NODE eq:commutator-intermediate-psi-bound, eq:commutator-intermediate-covd-psi-bound
REASON: The reference to lemma:covariant-schauder-estimates is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:covariant-schauder-estimates-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8773-L8773
DISPOSITION: NODE kernel:lem-commutator-integral#conclude
REASON: The reference to lemma:covariant-schauder-estimates is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-kernel:eq-prelim-estimate-weights-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8781-L8781
DISPOSITION: NODE kernel:lem-commutator-integral#conclude
REASON: The reference to kernel:eq-prelim-estimate-weights is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:commutator-intermediate-psi-bound-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8781-L8781
DISPOSITION: NODE kernel:lem-commutator-integral#conclude
REASON: The reference to eq:commutator-intermediate-psi-bound is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:commutator-intermediate-covd-psi-bound-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8781-L8781
DISPOSITION: NODE kernel:lem-commutator-integral#conclude
REASON: The reference to eq:commutator-intermediate-covd-psi-bound is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:commutator-intermediate-psi-bound-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8781-L8781
DISPOSITION: NODE kernel:lem-commutator-integral#conclude
REASON: The reference to eq:commutator-intermediate-psi-bound is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:cov-heat-operator-covd-commutator-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8809-L8809
DISPOSITION: NODE kernel:lem-commutator-derivative#frozen-endpoint-and-equation
REASON: The reference to eq:cov-heat-operator-covd-commutator is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-remark:A-YM-GF-drop-term-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8809-L8809
DISPOSITION: NODE kernel:lem-commutator-derivative#frozen-endpoint-and-equation
REASON: The reference to remark:A-YM-GF-drop-term is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:covariant-schauder-estimates-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8813-L8813
DISPOSITION: NODE kernel:lem-commutator-derivative#weighted-source
REASON: The reference to lemma:covariant-schauder-estimates is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-lossfactor-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8819-L8819
DISPOSITION: NODE kernel:lem-commutator-derivative#weighted-source
REASON: The reference to local:eq-lossfactor is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-local:eq-lossfactor-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8823-L8823
DISPOSITION: NODE kernel:lem-commutator-derivative#weighted-source
REASON: The reference to local:eq-lossfactor is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#ref-lemma:higher-regularity-covd-ibp-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8823-L8823
DISPOSITION: NODE kernel:lem-commutator-derivative#weighted-gradient
REASON: The reference to lemma:higher-regularity-covd-ibp is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-schauder-commutator-estimates#eqref-eq:duhamel-derivative-commutator-intermediate-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-schauder-commutator-estimates@L8838-L8838
DISPOSITION: NODE eq:duhamel-derivative-commutator-intermediate
REASON: The reference to eq:duhamel-derivative-commutator-intermediate is represented by its direct proof step or displayed relation at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-heuristic-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-heuristic-1@L7809-L7811
DISPOSITION: EXCLUDED
REASON: Abandoned frozen-time heat decomposition with a smooth remainder.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-heuristic-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-heuristic-2@L7821-L7826
DISPOSITION: EXCLUDED
REASON: Illustrative frozen-time paraproduct with omitted remainders; the available curvature estimates do not justify this method.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-heuristic-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-heuristic-3@L7828-L7830
DISPOSITION: EXCLUDED
REASON: Abandoned forward-time replacement and its initial condition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-heuristic-4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-heuristic-4@L7832-L7834
DISPOSITION: EXCLUDED
REASON: Kernel representation for the abandoned forward-time replacement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-heuristic-5
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-heuristic-5@L7836-L7842
DISPOSITION: EXCLUDED
REASON: Illustrates the incompatible derivative and heat kernel times in the abandoned replacement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-linear-decomposition
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-linear-decomposition@L7848-L7852
DISPOSITION: NODE local:eq-linear-decomposition
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-qB-eps-N
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-qB-eps-N@L7853-L7857
DISPOSITION: NODE local:eq-qB-eps-N
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-qB-N
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-qB-N@L7858-L7860
DISPOSITION: NODE local:eq-qB-N
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-philinear-N
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-philinear-N@L7866-L7869
DISPOSITION: NODE local:eq-philinear-N
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-pB-N
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-pB-N@L7874-L7877
DISPOSITION: NODE local:eq-pB-N
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:Duh-LWP-block
KIND: display
SOURCE: Yang-Mills_Global.tex#local:Duh-LWP-block@L7887-L7895
DISPOSITION: NODE local:Duh-LWP-block
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-Duhamel-N
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Duhamel-N@L7895-L7902
DISPOSITION: NODE local:eq-Duhamel-N
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-N-lo
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-N-lo@L7899-L7902
DISPOSITION: NODE local:eq-N-lo
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-Sdet-N
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Sdet-N@L7903-L7906
DISPOSITION: NODE local:eq-Sdet-N
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-higgsdet-N
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet-N@L7907-L7914
DISPOSITION: NODE local:eq-higgsdet-N
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-quadratic-N
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-quadratic-N@L7916-L7922
DISPOSITION: NODE local:eq-quadratic-N#connection, local:eq-quadratic-N#higgs-pair, local:eq-quadratic-N#mixed
REASON: Three independently reusable projections of the joint display.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-Z-z-N-combined
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Z-z-N-combined@L7923-L7929
DISPOSITION: NODE local:eq-Z-z-N-combined
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:text-Littlewood-Paley-blocks
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:text-Littlewood-Paley-blocks@L7931-L7936
DISPOSITION: NODE local:text-Littlewood-Paley-blocks
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-ll-theta
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-ll-theta@L7938-L7942
DISPOSITION: NODE local:eq-ll-theta
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-paraproduct
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:def-paraproduct@L7944-L7955
DISPOSITION: NODE local:def-paraproduct
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:e:defparaproduct
KIND: display
SOURCE: Yang-Mills_Global.tex#e:defparaproduct@L7945-L7949
DISPOSITION: NODE e:defparaproduct
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-trichotomy
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy@L7962-L7969
DISPOSITION: EXCLUDED
REASON: The flat trichotomy motivates the later covariant estimates. L7970 explicitly describes the support identity as having no direct covariant counterpart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:local:eq-trichotomy-term
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-term@L7970-L7973
DISPOSITION: EXCLUDED
REASON: The flat trichotomy motivates the later covariant estimates. L7970 explicitly describes the support identity as having no direct covariant counterpart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:sec:covariant_function_spaces
KIND: heading
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8204-L8205
DISPOSITION: EXCLUDED
REASON: Section heading records the covered boundary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:notation-unified
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:notation-unified@L8213-L8217
DISPOSITION: NODE local:notation-unified
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:object:eq-qb-Y
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-qb-Y@L8219-L8226
DISPOSITION: NODE object:eq-qb-Y#base, object:eq-qb-Y#mollified, object:eq-qb-Y#dyadic
REASON: Three independently reusable projections of the connection/Higgs direct sum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:object:eq-pb-Y
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-pb-Y@L8228-L8234
DISPOSITION: NODE object:eq-pb-Y#base, object:eq-pb-Y#mollified, object:eq-pb-Y#dyadic
REASON: Three independently reusable projections of the curvature-free direct sum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:object:eq-Duh-Y
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-Duh-Y@L8235-L8241
DISPOSITION: NODE object:eq-Duh-Y#with-curvature, object:eq-Duh-Y#without-curvature
REASON: Joint display maps to its two reusable Duhamel formulas.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-solution-space
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:def-solution-space@L8247-L8262
DISPOSITION: NODE local:def-solution-space
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-solution-space
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-solution-space@L8248-L8253
DISPOSITION: NODE local:eq-solution-space
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-solution-space-sequence
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-solution-space-sequence@L8254-L8259
DISPOSITION: NODE local:eq-solution-space-sequence
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:rem-solution-space-scaling
KIND: claim
SOURCE: Yang-Mills_Global.tex#local:rem-solution-space-scaling@L8264-L8266
DISPOSITION: EXCLUDED
REASON: Formal parabolic scaling observation at B=0 guides later parameter choices; it asserts no analytic norm equivalence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-modified-solution-space
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:def-modified-solution-space@L8271-L8289
DISPOSITION: NODE local:def-modified-solution-space
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-modified-solution-space
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-modified-solution-space@L8272-L8281
DISPOSITION: NODE local:eq-modified-solution-space
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-modified-solution-space-sequence
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-modified-solution-space-sequence@L8282-L8287
DISPOSITION: NODE local:eq-modified-solution-space-sequence
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-solution-spaces-hoelder
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-solution-spaces-hoelder@L8298-L8303
DISPOSITION: NODE local:lem-solution-spaces-hoelder
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-solution-spaces-hoelder
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-solution-spaces-hoelder@L8300-L8302
DISPOSITION: NODE local:eq-solution-spaces-hoelder
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-sol-different-regularities-weights
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-sol-different-regularities-weights@L8318-L8325
DISPOSITION: NODE local:lem-sol-different-regularities-weights
REASON: The labelled statement, notation or displayed definition is transcribed in this record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-philinear-N#kernel
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-philinear-N@L7871-L7873
DISPOSITION: NODE local:eq-philinear-N#kernel
REASON: This unlabelled formula, reusable estimate or proof step is recorded with its own prerequisites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-linear-decomposition#support
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-linear-decomposition@L7861-L7866
DISPOSITION: NODE local:eq-linear-decomposition#support
REASON: This unlabelled formula, reusable estimate or proof step is recorded with its own prerequisites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:Duh-LWP-block#initial-support
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:Duh-LWP-block@L7887-L7895
DISPOSITION: NODE local:Duh-LWP-block#initial-support
REASON: This unlabelled formula, reusable estimate or proof step is recorded with its own prerequisites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-higgsdet-N#linear
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet-N@L7911-L7914
DISPOSITION: NODE local:eq-higgsdet-N#linear
REASON: This unlabelled formula, reusable estimate or proof step is recorded with its own prerequisites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-paraproduct#infinite-sums
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-paraproduct@L7945-L7954
DISPOSITION: NODE local:def-paraproduct#infinite-sums
REASON: The unresolved bridge is explicit; the source gives no mathematical domain that resolves it.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-paraproduct#nonresonant-split
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-paraproduct@L7938-L7954
DISPOSITION: NODE local:def-paraproduct#nonresonant-split
REASON: This unlabelled formula, reusable estimate or proof step is recorded with its own prerequisites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:ext:spatial-Fourier-support
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:spatial-Fourier-support@L7962-L7969
DISPOSITION: EXCLUDED
REASON: The flat trichotomy motivates the later covariant estimates. L7970 explicitly describes the support identity as having no direct covariant counterpart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:ext:holder-interpolation
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:holder-interpolation@L8306-L8306
DISPOSITION: NODE ext:holder-interpolation
REASON: Standard input is recorded at its source use site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-solution-spaces-hoelder#endpoints
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-solution-spaces-hoelder@L8306-L8313
DISPOSITION: NODE local:lem-solution-spaces-hoelder#endpoints
REASON: This unlabelled formula, reusable estimate or proof step is recorded with its own prerequisites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-sol-different-regularities-weights#reweight
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-sol-different-regularities-weights@L8330-L8335
DISPOSITION: NODE local:lem-sol-different-regularities-weights#reweight
REASON: This unlabelled formula, reusable estimate or proof step is recorded with its own prerequisites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#discarded-motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7808-L7843
DISPOSITION: EXCLUDED
REASON: Opening comparison, cutoff illustration, ordinary symbol size, and the obstacles to the abandoned frozen-time and forward-time decompositions. The labelled abandoned displays have individual dispositions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-linear-decomposition#derivative-cost-pointer
KIND: citation
SOURCE: Yang-Mills_Global.tex#local:eq-linear-decomposition@L7862-L7864
DISPOSITION: EXCLUDED
REASON: The scaling observation points forward to a stochastic derivative estimate in §9.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-paraproduct#other-and-unmarked-sums
KIND: display
SOURCE: Yang-Mills_Global.tex#local:def-paraproduct@L7950-L7954
DISPOSITION: NODE local:def-paraproduct
REASON: The three other sector choices and the unrestricted bilinear sum enter the grouping definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-paraproduct#intended-use
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-paraproduct@L7957-L7959
DISPOSITION: EXCLUDED
REASON: Explains that applications use covariant lag-block sequences; the definition's stated carrier is broader.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-trichotomy#ordinary-zero
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy@L7963-L7965
DISPOSITION: EXCLUDED
REASON: The flat trichotomy motivates the later covariant estimates. L7970 explicitly describes the support identity as having no direct covariant counterpart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:local:eq-trichotomy-term#factor-order
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-term@L7974-L7975
DISPOSITION: EXCLUDED
REASON: Narrative pointers about a heuristic low–high ordering and negative temporal regularity; the high–low citation is an author question.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#standing-context
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8207-L8207
DISPOSITION: NODE local:eq-solution-space
REASON: Adopts the local horizon T, the lower scale, the Yang–Mills background and its curvature for §7; these are analytic context rather than carrier data.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-solution-space#conventions
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-solution-space@L8244-L8244
DISPOSITION: NODE local:eq-solution-space
REASON: The derivative convention enters the block norm; intended stochastic use is contextual.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-solution-space#zero-and-component
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-solution-space@L8260-L8261
DISPOSITION: NODE local:eq-solution-space, local:eq-solution-space-sequence
REASON: Zero-weight abbreviations and component versions belong to both displayed formulas.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-modified-solution-space#motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-modified-solution-space@L8268-L8269
DISPOSITION: NODE local:eq-modified-solution-space
REASON: The temporal-space reference supplies the meaning of its negative exponents; the frequency motivation supplies no estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:def-modified-solution-space#gain-and-context
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-modified-solution-space@L8290-L8294
DISPOSITION: EXCLUDED
REASON: Elementary comparison of the written scale exponents and explanation of the unweighted finite-r choice, with a forward pointer to §9.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-solution-spaces-hoelder#proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-solution-spaces-hoelder@L8305-L8314
DISPOSITION: NODE local:lem-solution-spaces-hoelder#endpoints, local:eq-solution-spaces-hoelder
REASON: The endpoint estimates feed the full interpolated display.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-sol-different-regularities-weights#comparison
KIND: display
SOURCE: Yang-Mills_Global.tex#local:lem-sol-different-regularities-weights@L8320-L8323
DISPOSITION: NODE local:lem-sol-different-regularities-weights
REASON: The unlabelled inequality is the theorem conclusion, with constant scope at L8324.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-sol-different-regularities-weights#scope-summary
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-sol-different-regularities-weights@L8327-L8327
DISPOSITION: EXCLUDED
REASON: Expository restatement of the theorem's trade between time weight and regularity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-sol-different-regularities-weights#proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-sol-different-regularities-weights@L8329-L8335
DISPOSITION: NODE local:lem-sol-different-regularities-weights#reweight
REASON: The pointwise weight comparison in the first checkpoint; the closing lines appear in checkpoint 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-section:main-local-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7808-L7808
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-main:eq-standard-Littlewood-Paley-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7808-L7808
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-main:eq-covariant-Littlewood-Paley-block-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7808-L7808
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-main:eq-covariant-Littlewood-Paley-block-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7808-L7808
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-main:eq-covariant-Littlewood-Paley-block-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7808-L7808
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#cite-KR06-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7808-L7808
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-heuristic-1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7812-L7812
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-section:preliminaries-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7816-L7816
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-heuristic-1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7820-L7820
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-heuristic-1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7827-L7827
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-heuristic-2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7827-L7827
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-heuristic-3-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7831-L7831
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-section:covariant-heat-kernel-estimates-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7835-L7835
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-heuristic-4-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7835-L7835
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-heuristic-4-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7835-L7835
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-heuristic-2-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7835-L7835
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-heuristic-5-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7843-L7843
DISPOSITION: EXCLUDED
REASON: Reference occurs inside the abandoned heuristic or background comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-linear-stochastic-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7846-L7846
DISPOSITION: EXCLUDED
REASON: Introductory pointer to other forcing equations; their actual use is mapped at L7905-L7927.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-A-quadratic-stochastic-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7846-L7846
DISPOSITION: EXCLUDED
REASON: Introductory pointer to other forcing equations; their actual use is mapped at L7905-L7927.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-mixed-quadratic-stochastic-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7846-L7846
DISPOSITION: EXCLUDED
REASON: Introductory pointer to other forcing equations; their actual use is mapped at L7905-L7927.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-Z-new-1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7846-L7846
DISPOSITION: EXCLUDED
REASON: Introductory pointer to other forcing equations; their actual use is mapped at L7905-L7927.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-z-new-4-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7846-L7846
DISPOSITION: EXCLUDED
REASON: Introductory pointer to other forcing equations; their actual use is mapped at L7905-L7927.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-prelim:eq-chi-N-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7846-L7846
DISPOSITION: NODE local:eq-linear-decomposition
REASON: The reference to prelim:eq-chi-N is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-linear-stochastic-integral-version-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7847-L7847
DISPOSITION: NODE local:eq-linear-decomposition
REASON: The reference to local:eq-linear-stochastic-integral-version is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-notation:dyadic-integers-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7857-L7857
DISPOSITION: NODE local:eq-linear-decomposition
REASON: The reference to notation:dyadic-integers is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-linear-decomposition-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7861-L7861
DISPOSITION: NODE local:eq-linear-decomposition#support-connection, local:eq-linear-decomposition
REASON: Recalls the already displayed sum to assert its finiteness by the connection-block support calculation; no self-edge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-object:lem-linear-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7864-L7864
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-qB-eps-N-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7866-L7866
DISPOSITION: NODE local:eq-linear-decomposition#support
REASON: The reference to local:eq-qB-eps-N is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-SYM-coordinates-eps-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7866-L7866
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-def:covariant-duhamel-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7879-L7879
DISPOSITION: NODE local:Duh-LWP-block
REASON: The reference to def:covariant-duhamel is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-C-simplified-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7886-L7886
DISPOSITION: EXCLUDED
REASON: Explains the curvature-including notation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-qB-N-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7895-L7895
DISPOSITION: NODE local:Duh-LWP-block
REASON: The reference names the localized kernel used in the Duhamel formula as specified at L7895.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-pB-N-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7895-L7895
DISPOSITION: NODE local:Duh-LWP-block
REASON: The reference names the localized kernel used in the Duhamel formula as specified at L7895.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-Sdet-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7905-L7905
DISPOSITION: NODE local:eq-Sdet-N
REASON: The reference to local:eq-Sdet is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-higgsdet-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7909-L7909
DISPOSITION: NODE local:eq-higgsdet-N
REASON: The reference to local:eq-higgsdet is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-A-quadratic-stochastic-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7918-L7918
DISPOSITION: NODE local:eq-quadratic-N#connection
REASON: The reference to local:eq-A-quadratic-stochastic is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-phi-quadratic-stochastic-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7919-L7919
DISPOSITION: NODE local:eq-quadratic-N#higgs-pair
REASON: The reference to local:eq-phi-quadratic-stochastic is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-mixed-quadratic-stochastic-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7920-L7920
DISPOSITION: NODE local:eq-quadratic-N#mixed
REASON: The reference to local:eq-mixed-quadratic-stochastic is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-Z-new-1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7926-L7926
DISPOSITION: NODE local:eq-Z-z-N-combined
REASON: The reference to local:eq-Z-new-1 is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-Z-new-7-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7926-L7926
DISPOSITION: NODE local:eq-Z-z-N-combined
REASON: The reference to local:eq-Z-new-7 is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-z-new-1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7927-L7927
DISPOSITION: NODE local:eq-Z-z-N-combined
REASON: The reference to local:eq-z-new-1 is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-z-new-4-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7927-L7927
DISPOSITION: NODE local:eq-Z-z-N-combined
REASON: The reference to local:eq-z-new-4 is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-prelim:eq-parameters-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7938-L7938
DISPOSITION: NODE local:eq-ll-theta
REASON: The reference to prelim:eq-parameters is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-e:defparaproduct-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7951-L7951
DISPOSITION: NODE local:def-paraproduct
REASON: The reference to e:defparaproduct is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-e:defparaproduct-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7951-L7951
DISPOSITION: NODE local:def-paraproduct
REASON: The reference to e:defparaproduct is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-local:def-paraproduct-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7961-L7961
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-local:rem-theta-low-high-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7962-L7962
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-local:rem-theta-high-low-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7962-L7962
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-trichotomy-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7970-L7970
DISPOSITION: EXCLUDED
REASON: The flat trichotomy motivates the later covariant estimates. L7970 explicitly describes the support identity as having no direct covariant counterpart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:Littlewood--Paley#cite-GIP15-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7970-L7970
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-Z-new-1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7970-L7970
DISPOSITION: EXCLUDED
REASON: The flat trichotomy motivates the later covariant estimates. L7970 explicitly describes the support identity as having no direct covariant counterpart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-Z-z-N-combined-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7970-L7970
DISPOSITION: EXCLUDED
REASON: The flat trichotomy motivates the later covariant estimates. L7970 explicitly describes the support identity as having no direct covariant counterpart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:Littlewood--Paley#cite-GIP15-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7974-L7974
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#eqref-local:eq-trichotomy-term-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7975-L7975
DISPOSITION: EXCLUDED
REASON: The flat trichotomy motivates the later covariant estimates. L7970 explicitly describes the support identity as having no direct covariant counterpart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:section:Littlewood--Paley#ref-local:lem-high-low-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7975-L7975
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:Littlewood--Paley#ref-local:def-modified-solution-space-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:Littlewood--Paley@L7975-L7975
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-main:thm-covariant-local-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8207-L8207
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-N-lo-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8207-L8207
DISPOSITION: NODE local:eq-solution-space
REASON: Adopts the previously defined lower dyadic scale for §7; the solution-space formula imposes this scale on each block at L8248.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-B-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8207-L8207
DISPOSITION: EXCLUDED
REASON: Adopts the Yang–Mills background for the analytic framework. This is shared §7 context, rather than an input needed to form the abstract direct sum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-local:notation-omit-B-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8207-L8207
DISPOSITION: EXCLUDED
REASON: Adopts the abbreviation F=F_B and the shared convention for covariant derivatives; the abstract direct sum does not use this notation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-Xwhite-K-final-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8211-L8211
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-y-final-new-last-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8211-L8211
DISPOSITION: EXCLUDED
REASON: Contextual citation or textual cross-reference; substantive uses have precise edge records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-kernel:def-kernels-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8226-L8226
DISPOSITION: NODE object:eq-qb-Y#base
REASON: Identifies the two representation-specific kernels that define the base direct sum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-qB-eps-N-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8226-L8226
DISPOSITION: NODE object:eq-qb-Y#mollified
REASON: The reference to local:eq-qB-eps-N is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-qB-N-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8226-L8226
DISPOSITION: NODE object:eq-qb-Y#dyadic
REASON: The reference to local:eq-qB-N is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-object:eq-qb-Y-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8226-L8226
DISPOSITION: NODE object:eq-qb-Y#base
REASON: Re-identifies the direct sum and explains why the Higgs summand uses p. There is no self-edge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-C-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8226-L8226
DISPOSITION: EXCLUDED
REASON: The coordinate Higgs PDE explains the choice of the curvature-free Higgs summand. It is not a prerequisite of the direct-sum definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-object:eq-qb-Y-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8234-L8234
DISPOSITION: NODE object:eq-Duh-Y#with-curvature
REASON: The q direct sum supplies only the with-curvature Duhamel formula at L8237.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-object:eq-pb-Y-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8234-L8234
DISPOSITION: NODE object:eq-Duh-Y#without-curvature
REASON: The p direct sum supplies only the curvature-free Duhamel formula at L8238.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-local:notation-unified-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8244-L8244
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-section:covariant-data-set-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8244-L8244
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-section:objects-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8244-L8244
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-notation:space-time-derivatives-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8244-L8244
DISPOSITION: NODE local:eq-solution-space
REASON: The reference to notation:space-time-derivatives is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-solution-space-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8261-L8261
DISPOSITION: NODE local:eq-solution-space
REASON: The reference to local:eq-solution-space is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-solution-space-sequence-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8261-L8261
DISPOSITION: NODE local:eq-solution-space-sequence
REASON: The reference to local:eq-solution-space-sequence is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-local:def-solution-space-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8265-L8265
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-section:local-paraproduct-estimates-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8265-L8265
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-section:lwp-nonlinear-estimate-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8265-L8265
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-section:Littlewood--Paley-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8268-L8268
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-solution-space-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8269-L8269
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-solution-space-sequence-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8269-L8269
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-solution-space-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8269-L8269
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-solution-space-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8269-L8269
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-def:temporal-regularity-space-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8269-L8269
DISPOSITION: NODE local:eq-modified-solution-space
REASON: The reference to def:temporal-regularity-space is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-e:small_constants-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8281-L8281
DISPOSITION: NODE local:eq-modified-solution-space
REASON: The reference to e:small_constants is consumed by the mapped result or source step at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#eqref-local:eq-modified-solution-space-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8290-L8290
DISPOSITION: EXCLUDED
REASON: Immediate observation about the displayed power of M; not a new prerequisite.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#ref-lemma:time-regularity-kolmogorov-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8293-L8293
DISPOSITION: EXCLUDED
REASON: Notation, explanatory comparison or forward pointer to a later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8842-L8842
DISPOSITION: EXCLUDED
REASON: Subsection heading records the owned source boundary.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:assumption-setup
KIND: assumption
SOURCE: Yang-Mills_Global.tex#local:assumption-setup@L8846-L8854
DISPOSITION: NODE local:lem-product-estimate, local:lem-product-negative-regularity, local:lem-low-high, local:lem-high-high, local:lem-high-low
REASON: The four setup conditions are local hypotheses of each theorem, including support of both sequences; this is not a standing-assumption graph leaf.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-estimate
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-product-estimate@L8858-L8872
DISPOSITION: NODE local:lem-product-estimate
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-product-estimate-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-product-estimate-p1@L8902-L8904
DISPOSITION: NODE local:eq-product-estimate-p1
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-negative-regularity
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-product-negative-regularity@L8922-L8934
DISPOSITION: NODE local:lem-product-negative-regularity
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-neg-c1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:lem-product-neg-c1@L8925-L8927
DISPOSITION: NODE local:lem-product-negative-regularity, local:eq-product-neg-e1
REASON: The source's five strict exponent and weight premises, with the exact label printed at L8925.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-product-neg-e1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-product-neg-e1@L8928-L8932
DISPOSITION: NODE local:eq-product-neg-e1
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-low-high
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-low-high@L8959-L8982
DISPOSITION: NODE local:lem-low-high
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-low-high-c1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-low-high-c1@L8962-L8964
DISPOSITION: NODE local:lem-low-high, local:eq-low-high-e1, local:eq-low-high-e2
REASON: Common hypotheses for both low–high conclusions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-low-high-e1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-low-high-e1@L8966-L8969
DISPOSITION: NODE local:eq-low-high-e1
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-low-high-c2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-low-high-c2@L8971-L8975
DISPOSITION: NODE local:lem-low-high, local:eq-low-high-e2
REASON: Two conditions added to the common hypotheses for the differentiated high factor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-low-high-e2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-low-high-e2@L8977-L8981
DISPOSITION: NODE local:eq-low-high-e2
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:rem-theta-low-high
KIND: claim
SOURCE: Yang-Mills_Global.tex#local:rem-theta-low-high@L8984-L8986
DISPOSITION: EXCLUDED
REASON: Explains why the negative-regularity stochastic low factor needs positive separation θ; does not supply an independent estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-low-high-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-low-high-p1@L8994-L8997
DISPOSITION: NODE local:eq-low-high-p1
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-low-high-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-low-high-p2@L9004-L9006
DISPOSITION: NODE local:eq-low-high-p2
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9020-L9042
DISPOSITION: NODE local:lem-high-high
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-high-c1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-high-c1@L9023-L9028
DISPOSITION: NODE local:lem-high-high, local:eq-high-high-e1
REASON: Premises for the joint sum-of-norms conclusion only.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-high-e1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-high-e1@L9030-L9033
DISPOSITION: NODE local:eq-high-high-e1
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-high-c2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-high-c2@L9035-L9037
DISPOSITION: NODE local:lem-high-high, local:eq-high-high-e2
REASON: Independent premises for the outer-derivative conclusion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-high-e2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-high-e2@L9039-L9041
DISPOSITION: NODE local:eq-high-high-e2
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-high-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-high-p1@L9075-L9081
DISPOSITION: NODE local:eq-high-high-p1
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-high-p1p
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-high-p1p@L9083-L9089
DISPOSITION: NODE local:eq-high-high-p1p
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-high-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-high-p2@L9113-L9116
DISPOSITION: NODE local:eq-high-high-p2
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-low
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-high-low@L9131-L9143
DISPOSITION: NODE local:lem-high-low
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-low-c1a
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-low-c1a@L9135-L9135
DISPOSITION: NODE local:lem-high-low, local:eq-high-low-e1
REASON: Source regularity and time-weight requirements, including the strict −1−η<α.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-low-c1b
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-low-c1b@L9136-L9136
DISPOSITION: NODE local:lem-high-low, local:eq-high-low-e1
REASON: The two strict conditions for the high-input tail and output scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-low-e1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-low-e1@L9138-L9142
DISPOSITION: NODE local:eq-high-low-e1
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:rem-theta-high-low
KIND: claim
SOURCE: Yang-Mills_Global.tex#local:rem-theta-high-low@L9146-L9148
DISPOSITION: EXCLUDED
REASON: Explains the later choice of κ, regularities and separation in §8; any exact parameter discharge belongs to the later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-high-low-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-high-low-p1@L9165-L9170
DISPOSITION: NODE local:eq-high-low-p1
REASON: The labelled theorem or displayed estimate is recorded at its statement and proof sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-estimate#block-minimum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-estimate@L8874-L8900
DISPOSITION: NODE local:lem-product-estimate#block-minimum
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-estimate#sum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-estimate@L8902-L8917
DISPOSITION: NODE local:lem-product-estimate#sum
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:ext:young-sewing
KIND: external
SOURCE: Yang-Mills_Global.tex#prelim:lem-product-temporal@L3584-L3585
DISPOSITION: NODE ext:young-sewing
REASON: Shared cited sewing input to the §3 temporal product lemma, emitted here once, outside the local ownership range.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-negative-regularity#extension-for-dyadic-blocks
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-negative-regularity@L8946-L8947
DISPOSITION: NODE local:lem-product-negative-regularity#extension-for-dyadic-blocks
REASON: Exposes the domain gap at the first consumer. The high–low application is mapped separately at L9154-L9155.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-negative-regularity#temporal-product
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-negative-regularity@L8941-L8950
DISPOSITION: NODE local:lem-product-negative-regularity#temporal-product
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-negative-regularity#sum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-negative-regularity@L8952-L8953
DISPOSITION: NODE local:lem-product-negative-regularity#sum
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-low-high#derivative-on-low
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-low-high@L8989-L8993
DISPOSITION: NODE local:lem-low-high#derivative-on-low
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-low-high#derivative-on-high
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-low-high@L8998-L9003
DISPOSITION: NODE local:lem-low-high#derivative-on-high
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#first-direct
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9049-L9054
DISPOSITION: NODE local:lem-high-high#first-direct
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#first-redistribute
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9055-L9073
DISPOSITION: NODE local:lem-high-high#first-redistribute
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#first-sum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9074-L9098
DISPOSITION: NODE local:lem-high-high#first-sum
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#second-outer-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9098-L9102
DISPOSITION: NODE local:lem-high-high#second-outer-derivative
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#second-distributed-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9103-L9112
DISPOSITION: NODE local:lem-high-high#second-distributed-derivative
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#second-block
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9098-L9113
DISPOSITION: NODE local:lem-high-high#second-block
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#second-sum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9117-L9126
DISPOSITION: NODE local:lem-high-high#second-sum
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-low#block
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-low@L9150-L9156
DISPOSITION: NODE local:lem-high-low#block
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-low#sum-low-input
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-low@L9158-L9163
DISPOSITION: NODE local:lem-high-low#sum-low-input
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-low#optimize-and-sum-high-input
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-low@L9164-L9175
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: The unlabelled estimate or substantive proof step receives an independent record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#introduction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8844-L8844
DISPOSITION: EXCLUDED
REASON: Announces the subsection without a mathematical assertion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-estimate#downstream-motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-estimate@L8856-L8856
DISPOSITION: EXCLUDED
REASON: Forward pointers to the fixed-point equations and the role of the product estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-estimate#positive-premises
KIND: display
SOURCE: Yang-Mills_Global.tex#local:lem-product-estimate@L8861-L8866
DISPOSITION: NODE local:lem-product-estimate
REASON: Unlabelled parameter constraints are part of the source theorem.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-estimate#positive-conclusion
KIND: display
SOURCE: Yang-Mills_Global.tex#local:lem-product-estimate@L8868-L8871
DISPOSITION: NODE local:lem-product-estimate
REASON: The unlabelled full-product bound is the theorem conclusion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-estimate#support-weight-comparison
KIND: display
SOURCE: Yang-Mills_Global.tex#local:lem-product-estimate@L8884-L8889
DISPOSITION: NODE local:lem-product-estimate#block-minimum
REASON: The support of U_M supplies precisely the cost of removing its time weight.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-estimate#aggregate-proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-estimate@L8874-L8918
DISPOSITION: NODE local:lem-product-estimate#block-minimum, local:eq-product-estimate-p1, local:lem-product-estimate#sum
REASON: Minimum block estimate, geometric sum, and uniform output-scale estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-negative-regularity#downstream-motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-negative-regularity@L8920-L8920
DISPOSITION: EXCLUDED
REASON: Describes intended stochastic and remainder inputs, with a forward pointer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-negative-regularity#sector-conclusions
KIND: display
SOURCE: Yang-Mills_Global.tex#local:lem-product-negative-regularity@L8933-L8933
DISPOSITION: NODE local:lem-product-negative-regularity
REASON: Three sector restrictions are separate conclusions using the same majorant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-negative-regularity#negative-temporal-norm-remark
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-negative-regularity@L8936-L8938
DISPOSITION: EXCLUDED
REASON: Explains the frequency gain from the modified norm; supplies no additional inequality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-product-negative-regularity#aggregate-proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-product-negative-regularity@L8940-L8954
DISPOSITION: NODE local:lem-product-negative-regularity#temporal-product, local:lem-product-negative-regularity#sum
REASON: Choose temporal exponents, derive a block bound and sum all three scales.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-low-high#downstream-motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-low-high@L8957-L8957
DISPOSITION: EXCLUDED
REASON: Forward pointer to terms of the local fixed point.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-low-high#aggregate-proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-low-high@L8989-L9016
DISPOSITION: NODE local:lem-low-high#derivative-on-low, local:eq-low-high-p1, local:lem-low-high#derivative-on-high, local:eq-low-high-p2
REASON: Two derivative placements and their different dyadic power sums.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#downstream-motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9018-L9018
DISPOSITION: EXCLUDED
REASON: Forward pointer to terms of the local fixed point.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#higgs-weight-remark
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9044-L9045
DISPOSITION: EXCLUDED
REASON: Explains why the first estimate allows η down to −2 for its later Higgs input.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-high#aggregate-proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-high@L9048-L9127
DISPOSITION: NODE local:lem-high-high#first-direct, local:lem-high-high#first-redistribute, local:lem-high-high#first-sum, local:lem-high-high#second-block, local:lem-high-high#second-sum
REASON: First estimate is the sum of two norm bounds; the second uses both bounds for the minimum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-low#downstream-motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-low@L9129-L9129
DISPOSITION: EXCLUDED
REASON: Forward pointer to terms of the local fixed point.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-low#rough-temporal-product-use
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-low@L9154-L9155
DISPOSITION: NODE local:lem-product-negative-regularity#extension-for-dyadic-blocks, local:lem-high-low#block
REASON: Second consumption site of the shared rough-input temporal multiplication gap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-high-low#aggregate-proof-region
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-high-low@L9150-L9176
DISPOSITION: NODE local:lem-high-low#block, local:lem-high-low#sum-low-input, local:lem-high-low#optimize-and-sum-high-input, local:eq-high-low-p1
REASON: Block estimate followed by low-input summation and optimization between both high-input endpoint estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-Y-final-new-7-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8856-L8856
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-y-final-new-5-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8856-L8856
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-Xwhite-K-final-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8856-L8856
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-y-final-new-last-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8856-L8856
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-Xwhite-K-final-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8856-L8856
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-y-final-new-last-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8856-L8856
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:assumption-setup-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8859-L8859
DISPOSITION: NODE local:lem-product-estimate
REASON: Reference to local:assumption-setup enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:assumption-setup-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8874-L8874
DISPOSITION: NODE local:lem-product-estimate#block-minimum
REASON: Reference to local:assumption-setup enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-3-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8875-L8875
DISPOSITION: NODE local:lem-product-estimate#block-minimum
REASON: Reference to local:eq-weighted-covariant-Schauder-3 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-4-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8876-L8876
DISPOSITION: NODE local:lem-product-estimate#block-minimum
REASON: Reference to local:eq-weighted-covariant-Schauder-4 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-product-estimate-p1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8905-L8905
DISPOSITION: NODE local:lem-product-estimate#sum
REASON: Reference to local:eq-product-estimate-p1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-Xwhite-K-final-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8920-L8920
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-phix-K-final-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8920-L8920
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:assumption-setup-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8923-L8923
DISPOSITION: NODE local:lem-product-negative-regularity
REASON: Reference to local:assumption-setup enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-product-neg-e1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8933-L8933
DISPOSITION: NODE local:lem-product-negative-regularity
REASON: Reference to local:eq-product-neg-e1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-product-neg-e1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8937-L8937
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:lem-product-negative-regularity-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8940-L8940
DISPOSITION: NODE local:lem-product-negative-regularity
REASON: Reference to local:lem-product-negative-regularity enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:lem-product-neg-c1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8941-L8941
DISPOSITION: NODE local:lem-product-negative-regularity#temporal-product
REASON: Reference to local:lem-product-neg-c1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8941-L8941
DISPOSITION: NODE local:lem-product-negative-regularity#temporal-product
REASON: Reference to local:eq-weighted-covariant-Schauder-2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:lem-solution-spaces-hoelder-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8941-L8941
DISPOSITION: NODE local:lem-product-negative-regularity#temporal-product
REASON: Uses the Hölder bound on the supported V_N factor at L8947–8950.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:lem-product-neg-c1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8952-L8952
DISPOSITION: NODE local:lem-product-negative-regularity#sum
REASON: Reference to local:lem-product-neg-c1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-product-neg-e1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8953-L8953
DISPOSITION: NODE local:eq-product-neg-e1
REASON: Reference to local:eq-product-neg-e1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-Y-final-new-5-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8957-L8957
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-Y-final-new-6-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8957-L8957
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-y-final-new-4-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8957-L8957
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:assumption-setup-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8960-L8960
DISPOSITION: NODE local:lem-low-high
REASON: Reference to local:assumption-setup enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-c1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8970-L8970
DISPOSITION: NODE local:eq-low-high-e2
REASON: Reference to local:eq-low-high-c1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-c1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8985-L8985
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:def-paraproduct-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8985-L8985
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-c1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8985-L8985
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-c1-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8985-L8985
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-trichotomy-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8985-L8985
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-section:Littlewood--Paley-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8985-L8985
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-e1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8989-L8989
DISPOSITION: NODE local:lem-low-high
REASON: Reference to local:eq-low-high-e1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:def-solution-space-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8989-L8989
DISPOSITION: NODE local:lem-low-high#derivative-on-low
REASON: Reference to local:def-solution-space enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-3-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8989-L8989
DISPOSITION: NODE local:lem-low-high#derivative-on-low
REASON: Reference to local:eq-weighted-covariant-Schauder-3 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-c1-5
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8994-L8994
DISPOSITION: NODE local:eq-low-high-p1
REASON: Reference to local:eq-low-high-c1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-e2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8998-L8998
DISPOSITION: NODE local:lem-low-high
REASON: Reference to local:eq-low-high-e2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:def-solution-space-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8998-L8998
DISPOSITION: NODE local:lem-low-high#derivative-on-high
REASON: Reference to local:def-solution-space enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-3-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8998-L8998
DISPOSITION: NODE local:lem-low-high#derivative-on-high
REASON: Reference to local:eq-weighted-covariant-Schauder-3 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-4-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8998-L8998
DISPOSITION: NODE local:lem-low-high#derivative-on-high
REASON: Reference to local:eq-weighted-covariant-Schauder-4 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-c1-6
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9003-L9003
DISPOSITION: NODE local:eq-low-high-e2
REASON: Reference to local:eq-low-high-c1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-e1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9003-L9003
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-c1-7
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9003-L9003
DISPOSITION: NODE local:eq-low-high-e2
REASON: Reference to local:eq-low-high-c1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-c2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9003-L9003
DISPOSITION: NODE local:eq-low-high-p2
REASON: Reference to local:eq-low-high-c2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-p2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9007-L9007
DISPOSITION: NODE local:eq-low-high-e2
REASON: Reference to local:eq-low-high-p2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-p1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9007-L9007
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-p2-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9007-L9007
DISPOSITION: NODE local:eq-low-high-e2
REASON: Reference to local:eq-low-high-p2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-low-high-p2-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9015-L9015
DISPOSITION: NODE local:eq-low-high-e2
REASON: Reference to local:eq-low-high-p2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-Y-final-new-3-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9018-L9018
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-Y-final-new-4-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9018-L9018
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-y-final-new-3-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9018-L9018
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-y-final-new-4-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9018-L9018
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:assumption-setup-5
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9021-L9021
DISPOSITION: NODE local:lem-high-high
REASON: Reference to local:assumption-setup enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:lem-nl-Y-high-high-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9044-L9044
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-c1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9044-L9044
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-e1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9049-L9049
DISPOSITION: NODE local:lem-high-high
REASON: Reference to local:eq-high-high-e1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-3-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9049-L9049
DISPOSITION: NODE local:lem-high-high#first-direct
REASON: Reference to local:eq-weighted-covariant-Schauder-3 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-e1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9055-L9055
DISPOSITION: NODE local:lem-high-high
REASON: Reference to local:eq-high-high-e1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-4-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9055-L9055
DISPOSITION: NODE local:lem-high-high#first-redistribute
REASON: Motivates choosing an admissible redistribution of the input weight before the separate application of weighted estimate 4 at L9060.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-4-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9060-L9060
DISPOSITION: NODE local:lem-high-high#first-redistribute
REASON: Reference to local:eq-weighted-covariant-Schauder-4 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-p1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9082-L9082
DISPOSITION: NODE local:eq-high-high-e1, local:lem-high-high#first-sum
REASON: Reference to local:eq-high-high-p1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-c1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9090-L9090
DISPOSITION: NODE local:lem-high-high#first-sum
REASON: Reference to local:eq-high-high-c1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-p1p-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9090-L9090
DISPOSITION: NODE local:lem-high-high#first-sum
REASON: Reference to local:eq-high-high-p1p enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-c1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9090-L9090
DISPOSITION: NODE local:lem-high-high#first-sum
REASON: Reference to local:eq-high-high-c1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-p1p-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9090-L9090
DISPOSITION: NODE local:lem-high-high#first-sum
REASON: Reference to local:eq-high-high-p1p enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-p1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9091-L9091
DISPOSITION: NODE local:eq-high-high-e1, local:lem-high-high#first-sum
REASON: Reference to local:eq-high-high-p1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-c1-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9091-L9091
DISPOSITION: NODE local:lem-high-high#first-sum
REASON: Reference to local:eq-high-high-c1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-p1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9091-L9091
DISPOSITION: NODE local:eq-high-high-e1, local:lem-high-high#first-sum
REASON: Reference to local:eq-high-high-p1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-p1-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9098-L9098
DISPOSITION: NODE local:eq-high-high-e1
REASON: Reference to local:eq-high-high-p1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-e1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9098-L9098
DISPOSITION: NODE local:lem-high-high
REASON: Reference to local:eq-high-high-e1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-e2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9098-L9098
DISPOSITION: NODE local:lem-high-high
REASON: Reference to local:eq-high-high-e2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:def-solution-space-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9098-L9098
DISPOSITION: NODE local:lem-high-high#second-outer-derivative
REASON: Reference to local:def-solution-space enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9098-L9098
DISPOSITION: NODE local:lem-high-high#second-outer-derivative
REASON: Reference to local:eq-weighted-covariant-Schauder-1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:def-solution-space-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9103-L9103
DISPOSITION: NODE local:lem-high-high#second-distributed-derivative
REASON: Reference to local:def-solution-space enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9103-L9103
DISPOSITION: NODE local:lem-high-high#second-distributed-derivative
REASON: Reference to local:eq-weighted-covariant-Schauder-1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-c2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9113-L9113
DISPOSITION: NODE local:eq-high-high-p2
REASON: Reference to local:eq-high-high-c2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-p2-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9118-L9118
DISPOSITION: NODE local:eq-high-high-e2, local:lem-high-high#second-sum
REASON: Reference to local:eq-high-high-p2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-c2-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9126-L9126
DISPOSITION: NODE local:lem-high-high#second-sum
REASON: Reference to local:eq-high-high-c2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-c2-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9126-L9126
DISPOSITION: NODE local:lem-high-high#second-sum
REASON: Reference to local:eq-high-high-c2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-high-p2-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9126-L9126
DISPOSITION: NODE local:eq-high-high-e2, local:lem-high-high#second-sum
REASON: Reference to local:eq-high-high-p2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-Y-final-new-6-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9129-L9129
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-y-final-new-4-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9129-L9129
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:assumption-setup-6
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9132-L9132
DISPOSITION: NODE local:lem-high-low
REASON: Reference to local:assumption-setup enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:lem-high-low-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9147-L9147
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-c1b-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9147-L9147
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:lem-high-low-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9147-L9147
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:def-paraproduct-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9147-L9147
DISPOSITION: EXCLUDED
REASON: Expository cross-reference or pointer to a later application. Direct proof uses are recorded at their own sites.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-e1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9150-L9150
DISPOSITION: NODE local:lem-high-low, local:eq-high-low-e1
REASON: Reference to local:eq-high-low-e1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-c1a-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9150-L9150
DISPOSITION: NODE local:lem-high-low#block
REASON: Reference to local:eq-high-low-c1a enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-c1b-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9150-L9150
DISPOSITION: NODE local:lem-high-low#block
REASON: Reference to local:eq-high-low-c1b enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-c1a-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9150-L9150
DISPOSITION: NODE local:lem-high-low#block
REASON: Reference to local:eq-high-low-c1a enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-c1b-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9150-L9150
DISPOSITION: NODE local:lem-high-low#block
REASON: Reference to local:eq-high-low-c1b enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:def-modified-solution-space-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9150-L9150
DISPOSITION: NODE local:lem-high-low#block
REASON: Reference to local:def-modified-solution-space enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#ref-local:lem-solution-spaces-hoelder-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9150-L9150
DISPOSITION: NODE local:lem-high-low#block
REASON: Reference to local:lem-solution-spaces-hoelder enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-weighted-covariant-Schauder-2-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9150-L9150
DISPOSITION: NODE local:lem-high-low#block
REASON: Reference to local:eq-weighted-covariant-Schauder-2 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-e1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9164-L9164
DISPOSITION: NODE local:lem-high-low, local:eq-high-low-e1
REASON: Reference to local:eq-high-low-e1 enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-c1b-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9171-L9171
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: Reference to local:eq-high-low-c1b enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-p1-1
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9171-L9171
DISPOSITION: NODE local:eq-high-low-e1, local:lem-high-low#complete-product
REASON: Explains how the dyadic summation bound, once established, closes the high–low estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-p1-2
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9171-L9171
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: Announces the proof of the displayed summation formula after explaining its role in the high–low bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-p1-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9171-L9171
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: Identifies the two members of the minimum as 1 and the indicated power of KM^(−θ).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-c1a-3
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9171-L9171
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: Reference to local:eq-high-low-c1a enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-p1-4
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9171-L9171
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: Uses the input inequality to make the first M-factor increasing up to the transition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-c1b-5
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9171-L9171
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: Reference to local:eq-high-low-c1b enters the mapped proof step or local statement hypotheses at this site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-p1-5
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9171-L9171
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: Uses the first output inequality to make the combined M-power decreasing after the transition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-p1-6
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9171-L9171
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: Compares the two geometric sums to the value at the transition M=K^(1/θ).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:section:local-paraproduct-estimates#eqref-local:eq-high-low-p1-7
KIND: citation
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9175-L9175
DISPOSITION: NODE local:lem-high-low#optimize-and-sum-high-input
REASON: Names the summation formula just proved by the two range estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-linear-decomposition#support-connection
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-linear-decomposition@L7861-L7866
DISPOSITION: NODE local:eq-linear-decomposition#support-connection
REASON: Cutoff support of the connection block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-linear-decomposition#support-higgs
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-linear-decomposition@L7866-L7873
DISPOSITION: NODE local:eq-linear-decomposition#support
REASON: The Higgs block uses the same cutoff support and fixed-scale stability argument as the connection block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:eq-higgsdet-N#linear-support
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet-N@L7911-L7914
DISPOSITION: NODE local:eq-higgsdet-N#linear-support
REASON: Initial Higgs propagator block vanishes before its first possible lag.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-higgsdet-N#support
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet-N@L7907-L7914
DISPOSITION: NODE local:eq-higgsdet-N#support
REASON: Support of the sum uses both independently supported contributions and is consumed at L9384.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#solution-spaces-heading
KIND: heading
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8209-L8209
DISPOSITION: EXCLUDED
REASON: Unlabelled solution-spaces subsection heading.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:sec:covariant_function_spaces#unified-motivation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#sec:covariant_function_spaces@L8211-L8211
DISPOSITION: EXCLUDED
REASON: Motivates the shared representation by the local equations; it imposes no condition on forming the direct sum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: section:local-paraproduct-estimates#local-lem-product-estimate#complete-product
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8902-L8918
DISPOSITION: NODE local:lem-product-estimate#complete-product
REASON: Consumer-local coverage of the infinite-sum passage and its finite majorant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: section:local-paraproduct-estimates#local-lem-product-negative-regularity#complete-products
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8952-L8954
DISPOSITION: NODE local:lem-product-negative-regularity#complete-products
REASON: Consumer-local coverage of the infinite-sum passage and its finite majorant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: section:local-paraproduct-estimates#local-lem-low-high#complete-derivative-on-low
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8989-L8998
DISPOSITION: NODE local:lem-low-high#complete-derivative-on-low
REASON: Consumer-local coverage of the infinite-sum passage and its finite majorant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: section:local-paraproduct-estimates#local-lem-low-high#complete-derivative-on-high
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L8998-L9015
DISPOSITION: NODE local:lem-low-high#complete-derivative-on-high
REASON: Consumer-local coverage of the infinite-sum passage and its finite majorant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: section:local-paraproduct-estimates#local-lem-high-high#complete-once-differentiated
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9074-L9098
DISPOSITION: NODE local:lem-high-high#complete-once-differentiated
REASON: Tracks both placements of one covariant derivative through their finite estimates and the common resonant sum majorant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: section:local-paraproduct-estimates#local-lem-high-high#complete-outer-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9098-L9127
DISPOSITION: NODE local:lem-high-high#complete-outer-derivative
REASON: Tracks one outer derivative of the resonant high–high sum from the two finite block bounds through the summation estimate and the unresolved completion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: section:local-paraproduct-estimates#local-lem-high-low#complete-product
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:local-paraproduct-estimates@L9165-L9176
DISPOSITION: NODE local:lem-high-low#complete-product
REASON: Consumer-local coverage of the infinite-sum passage and its finite majorant.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:qB-mixed-no-s#finite-domain
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#eq:qB-mixed-no-s@L8441-L8449
DISPOSITION: NODE eq:qB-mixed-no-s#finite-domain
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:qB-mixed-with-s#positive-source-time
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#eq:qB-mixed-with-s@L8451-L8458
DISPOSITION: NODE eq:qB-mixed-with-s#positive-source-time
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:pB-mixed-no-s
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:rem-Schauder-Duh-without-F@L8402-L8404
DISPOSITION: NODE eq:pB-mixed-no-s
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#backward-p
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8402-L8404
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#backward-p
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:dagger-laplacian-adjoint-relation#curvature-free
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#eq:dagger-laplacian-adjoint-relation@L8434-L8437
DISPOSITION: NODE eq:dagger-laplacian-adjoint-relation#curvature-free
REASON: The source Laplacian calculation is transported to the two p representations at positive source time.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:lemma:qB-mixed-all-derivatives#backward-right-action-commutator-p
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qB-mixed-all-derivatives@L8402-L8404
DISPOSITION: NODE lemma:qB-mixed-all-derivatives#backward-right-action-commutator-p
REASON: Records the specific unresolved source proof step and its direct inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:pB-mixed-with-s
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:rem-Schauder-Duh-without-F@L8402-L8404
DISPOSITION: NODE eq:pB-mixed-with-s
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:eq:pB-mixed-no-s#localized-initial
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:rem-Schauder-Duh-without-F@L8709-L8712
DISPOSITION: NODE eq:pB-mixed-no-s#localized-initial
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-covariant-Schauder#curvature-free-temporal-majorant
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-covariant-Schauder@L8577-L8610
DISPOSITION: NODE local:lem-covariant-Schauder#curvature-free-temporal-majorant
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:lem-covariant-Schauder#curvature-free-rough-time-ibp
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-covariant-Schauder@L8573-L8577
DISPOSITION: NODE local:lem-covariant-Schauder#curvature-free-rough-time-ibp
REASON: Records the specific unresolved source proof step and its direct inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-weighted-Schauder-p1#finite-or-smooth
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-Schauder-p1@L8652-L8657
DISPOSITION: NODE local:eq-weighted-Schauder-p1#finite-or-smooth
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-weighted-Schauder-p1#rough-carrier
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-Schauder-p1@L8652-L8657
DISPOSITION: NODE local:eq-weighted-Schauder-p1#rough-carrier
REASON: Records the specific unresolved source proof step and its direct inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-weighted-covariant-Schauder-2#per-m
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-weighted-covariant-Schauder-2@L8627-L8630
DISPOSITION: NODE local:eq-weighted-covariant-Schauder-2#per-m
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:prop-weighted-covariant-Schauder#curvature-free-partition
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-weighted-covariant-Schauder@L8652-L8657
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#curvature-free-partition
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:prop-weighted-covariant-Schauder#curvature-free-rough-partition
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-weighted-covariant-Schauder@L8652-L8657
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#curvature-free-rough-partition
REASON: Records the specific unresolved source proof step and its direct inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:prop-weighted-covariant-Schauder#curvature-free-partition-and-sum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-weighted-covariant-Schauder@L8675-L8685
DISPOSITION: NODE local:prop-weighted-covariant-Schauder#curvature-free-partition-and-sum
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:Duh-LWP-block#generic-p
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:Duh-LWP-block@L8744-L8750
DISPOSITION: NODE local:Duh-LWP-block#generic-p
REASON: Records the individual source projection and its defining proof inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/dyadic_spaces
REVIEWER: codex:/root/dyadic_review

ITEM: inv:local:eq-philinear-N#decomposition
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-philinear-N@L7866-L7873
DISPOSITION: NODE local:eq-philinear-N#decomposition
REASON: The full Higgs field used in the local nonlinear products must be identified with the sum of its defined blocks.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-integration
REVIEWER: codex:/root/dyadic_publication_review

ITEM: inv:defn:tau
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:tau@L13276-L13286
DISPOSITION: NODE defn:tau
REASON: Deterministic curvature, Higgs and first-drop time scales.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:star_objects#deterministic-forecast
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:star_objects@L13911-L13947
DISPOSITION: NODE defn:star_objects#deterministic-forecast
REASON: Forecast the smooth endpoint, next time and reference flow before agreement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expectation_one_step#deterministic-forecast-bounds
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expectation_one_step@L13995-L14039
DISPOSITION: NODE pr:expectation_one_step#deterministic-forecast-bounds
REASON: Deterministic adjacent-step and norm bounds on the unrestricted forecast.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:tau_L#certification-restriction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:tau_L@L13453-L13466
DISPOSITION: NODE defn:tau_L#stopping
REASON: The certification and restriction labels refer to the stopping-time proof obligation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:tau_tail_bound#positive-duration
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:tau_tail_bound@L13477-L13491
DISPOSITION: NODE le:tau_tail_bound#positive
REASON: Normalize the positive-duration alias to the fixed-input positivity step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:time_steps#closed-endpoint
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:one_step_iteration_scheme@L13510-L13513
DISPOSITION: NODE defn:time_steps#endpoint
REASON: Normalize the closed-endpoint alias to the exact cutoff and compatibility obligation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expectation_one_step#frozen-forecast
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expectation_one_step@L13966-L13983
DISPOSITION: NODE pr:expectation_one_step#forecast
REASON: The two forecast labels describe the same fixed first history and matching on agreement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expectation_one_step#indicator-and-constant
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expectation_one_step@L13983-L14043
DISPOSITION: NODE pr:expectation_one_step#remove-indicator
REASON: The indicator and constant alias uses the signed bracket bound and the same uniform coefficient.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:heat_flow_norm_sol_norm#printed-range
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:heat_flow_norm_sol_norm@L13557-L13569
DISPOSITION: NODE le:heat_flow_norm_sol_norm#printed-range
REASON: Dyadic norm conversion in the range verified by the printed weight.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:heat_flow_norm_sol_norm#candidate-weight
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:heat_flow_norm_sol_norm@L13557-L13569
DISPOSITION: EXCLUDED
REASON: Candidate proof extension beyond the range consumed by the two roots. See the printed-range projection and its explicit use at L13554 and L14443.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:tau#curvature-energy-drop
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:tau@L13282-L13285
DISPOSITION: NODE defn:tau#curvature-energy-drop
REASON: Identify curvature energy decrease with twice the integrated dissipation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:tau#energy-drop-source-identity
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:def-time-scales@L1993-L1997
DISPOSITION: NODE defn:tau#curvature-energy-drop
REASON: Compare the stated integrated-dissipation scale and the squared-curvature drop with the same two-form normalization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:ordinary-iteration#heuristic-doubling
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:global-theory@L14095-L14116
DISPOSITION: EXCLUDED
REASON: Heuristic deterministic doubling after dropping bad events. The main roots consume the modified stochastic iteration and its actual nonaccumulation and moment bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:section:global-theory
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:global-theory@L13263-L13266
DISPOSITION: EXCLUDED
REASON: Section delimiter.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:text-Psit
KIND: definition
SOURCE: Yang-Mills_Global.tex#text-Psit@L13269-L13272
DISPOSITION: NODE defn:tau
REASON: Notation for the smooth YM time slice used in first-crossing definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:roughpart_smallness
KIND: display
SOURCE: Yang-Mills_Global.tex#e:roughpart_smallness@L13375-L13389
DISPOSITION: NODE defn:L_admissible
REASON: Rough-part smallness threshold in both global norm carriers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:remark:logtimestep-stepupperbound
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#remark:logtimestep-stepupperbound@L13446-L13448
DISPOSITION: NODE pr:admissible_timescale, le:close_YM_connection#active-scale
REASON: Fix the logarithmic coefficient first and keep the deterministic step cap available for later smallness choices.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:notation:YMHF
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:YMHF@L13517-L13520
DISPOSITION: NODE defn:one_step_iteration_scheme
REASON: Distinguish the two smooth flows from rough and smooth initial connections.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_star_objects
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_star_objects@L13628-L13632
DISPOSITION: NODE defn:time_steps#planned-step, defn:time_steps#stopped-duration
REASON: Starred deterministic trajectories and separately future linear noise
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_mid_iteration1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid_iteration1@L13808-L13809
DISPOSITION: NODE le:iteration_deterministic_bounds_mid_iteration
REASON: Actual deterministic energy bound's curl square evaluated on full rough inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_mid_iteration2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid_iteration2@L13810-L13811
DISPOSITION: NODE le:iteration_deterministic_bounds_mid_iteration
REASON: Actual deterministic energy bound's curvature–curl cross term evaluated on full rough inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_mid_iteration3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid_iteration3@L13812-L13813
DISPOSITION: NODE le:iteration_deterministic_bounds_mid_iteration
REASON: Actual deterministic energy bound's curvature–bracket cross term evaluated on full rough inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_mid_iteration4
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid_iteration4@L13815-L13816
DISPOSITION: NODE le:iteration_deterministic_bounds_mid_iteration
REASON: Actual deterministic energy bound's weighted Higgs term evaluated on full rough inputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration1@L13839-L13840
DISPOSITION: NODE pr:expansion_iteration
REASON: Actual curl square after replacing the rough input by the linear convolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration2@L13841-L13842
DISPOSITION: NODE pr:expansion_iteration
REASON: Actual curvature–curl term after replacing the rough input by the linear convolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration3@L13843-L13844
DISPOSITION: NODE pr:expansion_iteration
REASON: Actual curvature–bracket term after replacing the rough input by the linear convolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration4
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration4@L13846-L13847
DISPOSITION: NODE pr:expansion_iteration
REASON: Actual weighted scalar Higgs term after replacing the rough input by the linear convolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration_star1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration_star1@L13971-L13972
DISPOSITION: NODE pr:expectation_one_step#forecast
REASON: Planned curl square used under conditional comparison on the agreement event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration_star2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration_star2@L13973-L13974
DISPOSITION: NODE pr:expectation_one_step#forecast
REASON: Planned curvature–curl term used under conditional comparison on the agreement event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration_star3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration_star3@L13976-L13977
DISPOSITION: NODE pr:expectation_one_step#forecast
REASON: Planned signed curvature–bracket term used under conditional comparison on the agreement event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration_star4
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration_star4@L13979-L13980
DISPOSITION: NODE pr:expectation_one_step#forecast
REASON: Planned absolute weighted Higgs term used under conditional comparison on the agreement event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration_Dec1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration_Dec1@L13818-L13824
DISPOSITION: NODE le:iteration_deterministic_bounds_mid_iteration
REASON: Actual decrease with curvature loss and both Higgs components.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration_Dec2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration_Dec2@L13823-L13825
DISPOSITION: NODE le:iteration_deterministic_bounds_mid_iteration
REASON: Maximum of the integrated and endpoint-sized quartic decrease terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_mid_iteration1_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid_iteration1_mid@L13860-L13864
DISPOSITION: NODE pr:expansion_iteration#curl-square-error
REASON: Remainder regularity and scale factors in the curl-square error.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_deterministic_bounds_iteration_star
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration_star@L13968-L13981
DISPOSITION: NODE pr:expectation_one_step#forecast
REASON: Identity of all four forecast terms with actual terms after multiplication by the agreement indicator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:iteration_basic_bounds#shifted-background
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:iteration_basic_bounds@L13719-L13725
DISPOSITION: NODE le:iteration_basic_bounds#shifted-background
REASON: Check the deterministic local hypotheses for a restarted interval.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_F_endtime_lowerbound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_F_endtime_lowerbound@L13727-L13735
DISPOSITION: NODE e:iteration_F_endtime_lowerbound
REASON: Integrated derivative control for the smooth background curvature.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:two_timesteps_relation
KIND: display
SOURCE: Yang-Mills_Global.tex#e:two_timesteps_relation@L13745-L13751
DISPOSITION: NODE e:two_timesteps_relation
REASON: Control the preceding actual duration by the next smooth time scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:iteration_basic_bounds#rough-endpoint
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:iteration_basic_bounds@L13736-L13744
DISPOSITION: NODE le:iteration_basic_bounds#rough-endpoint
REASON: Small stopped nonlinear remainders in the new smooth norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:iteration_basic_bounds
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:iteration_basic_bounds@L13719-L13752
DISPOSITION: EXCLUDED
REASON: The modified iteration uses its own corresponding subresults. Its proof by analogy repeats the relevant substeps, including the changed transferred-noise term at L14484.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:iteration_deterministic_bounds_mid_iteration
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:iteration_deterministic_bounds_mid_iteration@L13801-L13827
DISPOSITION: NODE le:iteration_deterministic_bounds_mid_iteration
REASON: Apply the deterministic four-term energy estimate on the actual interval.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expansion_iteration#curl-square-error
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expansion_iteration@L13831-L13833
DISPOSITION: NODE pr:expansion_iteration#curl-square-error
REASON: Replace the rough input by its linear term in the curl square.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expansion_iteration#curvature-curl-error
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expansion_iteration@L13831-L13833
DISPOSITION: NODE pr:expansion_iteration#curvature-curl-error
REASON: Estimate the curvature–curl replacement error by integration by parts.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expansion_iteration#curvature-bracket-error
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expansion_iteration@L13831-L13833
DISPOSITION: NODE pr:expansion_iteration#curvature-bracket-error
REASON: Bound the difference of the curvature–bracket terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expansion_iteration#higgs-error
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expansion_iteration@L13831-L13833
DISPOSITION: NODE pr:expansion_iteration#higgs-error
REASON: Absorb the Higgs replacement error in the deterministic decrease.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expansion_iteration
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:expansion_iteration@L13831-L13850
DISPOSITION: NODE pr:expansion_iteration
REASON: Replace all four rough energy contributions by linear stochastic terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_F_bounds1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_F_bounds1@L13722-L13725
DISPOSITION: NODE le:iteration_basic_bounds#shifted-background
REASON: Positive-time pointwise curvature bound on the planned interval.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:iteration_F_bounds2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_F_bounds2@L13727-L13731
DISPOSITION: NODE le:iteration_basic_bounds#shifted-background
REASON: Smooth reference L² curvature bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:Aroughpart_crude_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Aroughpart_crude_bound@L13736-L13739
DISPOSITION: NODE le:iteration_basic_bounds#rough-endpoint
REASON: Rough connection norm at the stopped endpoint.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:phiroughpart_crude_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:phiroughpart_crude_bound@L13740-L13744
DISPOSITION: NODE le:iteration_basic_bounds#rough-endpoint
REASON: Rough Higgs norm at the stopped endpoint.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:dec_star
KIND: display
SOURCE: Yang-Mills_Global.tex#e:dec_star@L13936-L13948
DISPOSITION: NODE defn:star_objects
REASON: Deterministic forecast curvature and high-Higgs decrease.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:one_step_change
KIND: display
SOURCE: Yang-Mills_Global.tex#e:one_step_change@L13960-L13964
DISPOSITION: NODE pr:expectation_one_step
REASON: Conditional cap-independent upper bound used by the active-scale argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:close_YM_connection_assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#e:close_YM_connection_assumption@L14055-L14060
DISPOSITION: NODE le:close_YM_connection#active-scale
REASON: Small-decrease hypothesis and strict exclusion of the integer cap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:close_YM_connection
KIND: display
SOURCE: Yang-Mills_Global.tex#e:close_YM_connection@L14061-L14064
DISPOSITION: NODE le:close_YM_connection
REASON: Endpoint curvature lower bound used by modified half-step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:fig:iteration_scheme
KIND: heading
SOURCE: Yang-Mills_Global.tex#fig:iteration_scheme@L13684-L13699
DISPOSITION: EXCLUDED
REASON: Illustration of the time-step definition with no additional claim.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:sec:iteration
KIND: heading
SOURCE: Yang-Mills_Global.tex#sec:iteration@L13612-L13615
DISPOSITION: EXCLUDED
REASON: Section delimiter and distinction between the ordinary and modified iteration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:tau#first-crossing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:tau@L13282-L13285
DISPOSITION: NODE defn:tau#first-crossing
REASON: Attainment of the first curvature drop crossing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:covariant_Holder_global
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:covariant_Holder_global@L13363-L13373
DISPOSITION: NODE defn:covariant_Holder_global
REASON: Global covariant Hölder norm along smooth background flow.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:L_admissible
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:L_admissible@L13376-L13389
DISPOSITION: NODE defn:L_admissible
REASON: Admissible split and deterministic planned horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:admissible_timescale#small-product
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:admissible_timescale@L13400-L13411
DISPOSITION: NODE pr:admissible_timescale#small-product
REASON: Discharge the rough-flow hypothesis on the planned horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:admissible_timescale
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:admissible_timescale@L13392-L13396
DISPOSITION: NODE pr:admissible_timescale
REASON: Admissible gauge-aligned local background on the planned horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:tau_L
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:tau_L@L13452-L13461
DISPOSITION: NODE defn:tau_L
REASON: Lifetime defined by the local event and fixed-horizon linear tests.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:tau_L#stopping
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:tau_L@L13453-L13460
DISPOSITION: NODE defn:tau_L#stopping
REASON: Past-measurable and restriction-compatible lifetime certification.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:tau_tail_bound#extend-background
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:tau_tail_bound@L13484-L13484
DISPOSITION: NODE le:tau_tail_bound#extend-background
REASON: Continue the admitted background for the uniform linear bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:tau_tail_bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:tau_tail_bound@L13469-L13475
DISPOSITION: NODE le:tau_tail_bound
REASON: Lower-tail probability at a fixed candidate lifetime.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:tau_tail_bound#positive
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:tau_tail_bound@L13469-L13475
DISPOSITION: NODE le:tau_tail_bound#positive
REASON: Strict positivity of the whole stopped lifetime.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:time_steps#endpoint
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:one_step_iteration_scheme@L13510-L13513
DISPOSITION: NODE defn:time_steps#endpoint
REASON: Certification and evaluation through the closed lifetime endpoint.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:time_steps#next-state
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:time_steps@L13662-L13678
DISPOSITION: NODE defn:time_steps#next-state
REASON: Evaluate norms and choose the next admissible stopped state through countable tests.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:one_step_iteration_scheme
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:one_step_iteration_scheme@L13496-L13515
DISPOSITION: NODE defn:one_step_iteration_scheme
REASON: Deterministic smooth and stopped stochastic rough parts.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:heat_flow_norm_sol_norm#scalar
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:heat_flow_norm_sol_norm@L13564-L13567
DISPOSITION: NODE le:heat_flow_norm_sol_norm#scalar
REASON: Convert covariant dyadic block bounds to scalar heat-flow norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:heat_flow_norm_sol_norm#connection-error
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:heat_flow_norm_sol_norm@L13557-L13562
DISPOSITION: EXCLUDED
REASON: The root proof uses the error estimate inside the printed-range projection. At the unused larger β values the printed time weight can diverge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:heat_flow_norm_sol_norm
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:heat_flow_norm_sol_norm@L13557-L13569
DISPOSITION: EXCLUDED
REASON: Root consumers at L13554 and L14443 use the printed-range projection. The full displayed range requires a separate estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:remainder_estimate#blocks
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:remainder_estimate@L13527-L13532
DISPOSITION: NODE pr:remainder_estimate#blocks
REASON: Subtract the linear convolutions and change the block derivative background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:remainder_estimate
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:remainder_estimate@L13525-L13538
DISPOSITION: NODE pr:remainder_estimate
REASON: Stopped remainder after subtraction of the linear noise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:rmk:tau_lower_bound
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#rmk:tau_lower_bound@L13289-L13299
DISPOSITION: NODE defn:tau#first-crossing, e:timestep2_lower_bound
REASON: Prove attainment of the first hit and bound it in terms of initial curvature.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:timestep2_lower_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:timestep2_lower_bound@L13295-L13299
DISPOSITION: NODE e:timestep2_lower_bound
REASON: Quantitative lower bound used in the active-scale argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:T2_decrease_consequence
KIND: display
SOURCE: Yang-Mills_Global.tex#e:T2_decrease_consequence@L13324-L13329
DISPOSITION: NODE e:T2_decrease_consequence
REASON: Upper bound on the curvature drop through the first hit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:tau_smallness
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:tau_smallness@L13302-L13311
DISPOSITION: NODE le:tau_smallness
REASON: Discharge the local background-flow condition on the reference scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:tau_smallness
KIND: display
SOURCE: Yang-Mills_Global.tex#e:tau_smallness@L13304-L13309
DISPOSITION: NODE le:tau_smallness#curvature-smallness
REASON: Scaled L² in time curvature smallness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:tau_smallness#loss
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:tau_smallness@L13330-L13358
DISPOSITION: NODE le:tau_smallness#loss
REASON: Control the weighted loss, including the higher curvature norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:smooth_part_evolution
KIND: display
SOURCE: Yang-Mills_Global.tex#e:smooth_part_evolution@L13504-L13507
DISPOSITION: NODE defn:one_step_iteration_scheme
REASON: Smooth field outputs on the planned deterministic horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:rough_part_evolution
KIND: display
SOURCE: Yang-Mills_Global.tex#e:rough_part_evolution@L13510-L13514
DISPOSITION: NODE defn:one_step_iteration_scheme
REASON: Subtract the smooth outputs on the actual stopped horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:solution_decom
KIND: display
SOURCE: Yang-Mills_Global.tex#e:solution_decom@L13527-L13532
DISPOSITION: NODE pr:remainder_estimate#blocks
REASON: Unregularized linear fields and stopped local block remainders.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:Arough_heat_flow_norm_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Arough_heat_flow_norm_bound@L13557-L13563
DISPOSITION: EXCLUDED
REASON: Root consumers at L13554 and L14443 use the printed-range projection. The full displayed range requires a separate estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:phirough_heat_flow_norm_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:phirough_heat_flow_norm_bound@L13564-L13568
DISPOSITION: NODE le:heat_flow_norm_sol_norm#scalar
REASON: Global Higgs norm follows from two first-order derivative estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:e:Lm_lower_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Lm_lower_bound@L13668-L13678
DISPOSITION: NODE defn:time_steps#next-state
REASON: Energy-based floor in the least admissible next scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:time_steps#planned-step
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:time_steps@L13634-L13650
DISPOSITION: NODE defn:time_steps#planned-step
REASON: Construct the history-measurable deterministic forecast.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:time_steps#stopped-duration
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:time_steps@L13651-L13662
DISPOSITION: NODE defn:time_steps#stopped-duration
REASON: Restart the lifetime with the future shifted driving noises.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:ext:relative-stopping-time-addition
KIND: external
SOURCE: Yang-Mills_Global.tex#defn:time_steps@L13657-L13662
DISPOSITION: NODE ext:relative-stopping-time-addition
REASON: Addition of a stopping time in the stopped time-shifted filtration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:time_steps
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:time_steps@L13618-L13682
DISPOSITION: NODE defn:time_steps
REASON: Ordinary iteration with planned and actual horizons.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:rmk:iteration_measurability
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#rmk:iteration_measurability@L13705-L13713
DISPOSITION: EXCLUDED
REASON: The modified stopped scheme states its own quantities used by the source proof. This unmodified-scheme remark is not cited there.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:close_YM_connection#active-scale
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:close_YM_connection@L14054-L14060
DISPOSITION: NODE le:close_YM_connection#active-scale
REASON: Exclude the dissipation, Higgs and integer branches of the planned scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:le:close_YM_connection
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:close_YM_connection@L14052-L14065
DISPOSITION: NODE le:close_YM_connection
REASON: The smooth background has large curvature when deterministic decrease is small.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:defn:star_objects
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:star_objects@L13911-L13949
DISPOSITION: NODE defn:star_objects
REASON: Energy-only forecast scale and ordinary iteration agreement event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expectation_one_step#forecast
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expectation_one_step@L13958-L13965
DISPOSITION: NODE pr:expectation_one_step#forecast
REASON: Condition the unrestricted ordinary forecast on the preceding stopped history.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expectation_one_step#remove-indicator
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expectation_one_step@L13958-L13965
DISPOSITION: NODE pr:expectation_one_step#remove-indicator
REASON: Estimate the four ordinary conditional contributions on the agreement event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:pr:expectation_one_step
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:expectation_one_step@L13958-L13965
DISPOSITION: NODE pr:expectation_one_step
REASON: Cap-independent conditional upper bound for one ordinary step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-lifetime-core
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:sec:conclusions
KIND: heading
SOURCE: Yang-Mills_Global.tex#sec:conclusions@L15345-L15350
DISPOSITION: EXCLUDED
REASON: Section heading and navigation to the proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15352-L15362
DISPOSITION: NODE prop:det-time-energy-bound
REASON: The two conditional moments are bounded at deterministic times with different initial-data dependence. The exact initial split is already covered by inv:global-initial-split. The original #unconditional alias, A’s #uncondition and B’s #unconditional-domination belong to thm:global_soft#deterministic-moments in inv:joint-global-proof. Its selected reverse-Fatou route uses the fixed-data envelope.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound#intro
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15364-L15365
DISPOSITION: EXCLUDED
REASON: Proof-order navigation before the shared global theorem proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#intro
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15372-L15373
DISPOSITION: EXCLUDED
REASON: Navigation to the one-step estimate and its proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15374-L15379
DISPOSITION: NODE lemma:inv-norm-estimate-time-step
REASON: One closed-right stopped interval and the uniform inverse-time bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#witness-target
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15381-L15384
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#unit-time-witness, lemma:inv-norm-estimate-time-step#identify-norm
REASON: The original #witness alias includes the old shift, closed-endpoint input, connection smallness, new local YM witness, YM unit-time continuation and weighted curvature. These derivations have their own proof-region dispositions below. This region specifies the paired unit-time witness and pathwise identification.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#derivative-smoothing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15385-L15392
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#positive-time-curvature
REASON: Terminal derivative at positive time and the two integrable curvature weights.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:eq:inv-norm-bd-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:inv-norm-bd-intermediate@L15394-L15396
DISPOSITION: NODE eq:inv-norm-bd-intermediate
REASON: Intermediate pointwise bound on the weighted undifferentiated curvature and Higgs terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#components
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15397-L15402
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#components
REASON: Local representative and the full local remainders on the stopped step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#shifted-background
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15402-L15402
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#shifted-background
REASON: Continue the old background before its positive-time shift, separate from the new unit-time witness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:eq:inv-norm-bd-admissibility
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:inv-norm-bd-admissibility@L15404-L15407
DISPOSITION: NODE eq:inv-norm-bd-admissibility
REASON: Both incoming rough bounds in their respective representation and smoothing horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:eq:inv-norm-bd-adjusted-admissibility
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:inv-norm-bd-adjusted-admissibility@L15408-L15412
DISPOSITION: NODE eq:inv-norm-bd-adjusted-admissibility
REASON: Restrict the original planned comparison with its chosen gauge, smooth comparison flow and smallness data. The left side contains derivatives of order zero and one. The incoming heat norm on the right uses order zero.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#commented-adjusted-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15413-L15417
DISPOSITION: EXCLUDED
REASON: Inactive alternate calculation commented out in the pinned TeX.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:eq:Bmod_t-gronwall-control
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Bmod_t-gronwall-control@L15419-L15430
DISPOSITION: NODE eq:Bmod_t-gronwall-control
REASON: Restrict the loss from the planned original background, use the continued old flow through t+T to compare shifted curvature terms, then raise curvature order to two.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#connection-stop-cutoff
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15435-L15438
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#closed-endpoint
REASON: A’s closed-endpoint and B’s endpoint-input use both fixed-reference tests and the modified step’s actual-lifetime restriction. This is the one-form instance on the chosen shifted evolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#connection-smallness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15431-L15463
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#connection-smallness
REASON: Choose the two-derivative curvature one-form norm and restart the given linear evolution from its positive smooth trace at half smoothing time. The smooth composition law is used there, with the rough trace compatibility exposed. A’s connection-smallness and B’s one-form-smoothing map here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#new-local-witness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15463-L15466
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#new-local-witness
REASON: Invoke the rough-flow existence proposition and use its order-zero curvature comparison on the local horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#ym-witness-to-one
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15463-L15469
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#ym-witness-to-one
REASON: Continue the new YM witness from a smooth positive slice through one. This is the pure curvature input from A’s flow-to-one and B’s unit-time-witness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#positive-time-curvature
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15467-L15480
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#ym-witness-to-one, lemma:inv-norm-estimate-time-step#positive-time-curvature
REASON: Bound the pure curvature along the continued new YM flow using the original planned smooth plus comparison, curvature monotonicity, adjoint scalar smoothing and the cap. The weighted derivative is mapped in the preceding positive-time region.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#local-scalar-witness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15481-L15484
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#local-scalar-witness
REASON: Construct scalar heat trajectories on the new and old backgrounds with the traces matched by the selected perturbation gauge. Rough trace existence and compatibility remain explicit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#higgs-components
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15481-L15500
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#higgs-bound, lemma:inv-norm-estimate-time-step#higgs-components
REASON: The original #higgs alias includes the matched scalar construction, components, deterministic remainder, stochastic and linear estimates and final scalar bound. Here the component proof separates the late-time estimate, positive-time composition from the smooth rough-linear trace and smooth contribution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#deterministic-higgs-remainder
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15501-L15508
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#deterministic-higgs-remainder, lemma:inv-norm-estimate-time-step#higgs-bound
REASON: Use the original restricted M_T(B̃,10) with the tenth power of the order-two term, then apply shifted scalar smoothing. Record the deterministic smallness powers and combination in both relative-time branches.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#higgs-stop-cutoff
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15509-L15512
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#closed-endpoint
REASON: Use the same actual-lifetime restriction to apply the fixed-reference scalar linear cutoff at the closed endpoint.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#higgs-stochastic-remainder
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15513-L15522
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#higgs-bound
REASON: Separate stochastic remainder estimate and absorption of the Higgs component losses.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#continue-and-identify
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15522-L15526
DISPOSITION: NODE lemma:inv-norm-estimate-time-step#unit-time-witness, lemma:inv-norm-estimate-time-step#higgs-bound, lemma:inv-norm-estimate-time-step#identify-norm
REASON: Extend the local scalar trajectory along the same unit-time YM witness, bound it through one, and identify the norm. The measurable evaluation has the existing root owner.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#inverse-moments-navigation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15529-L15529
DISPOSITION: EXCLUDED
REASON: Navigation from the one-step bound to inverse moments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inv-norm-estimate-time-step#commented-inverse-moments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inv-norm-estimate-time-step@L15530-L15531
DISPOSITION: EXCLUDED
REASON: Inactive alternative text commented out in the pinned TeX.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:taumod-uniform-exp-bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:taumod-uniform-exp-bound@L15534-L15540
DISPOSITION: NODE lemma:taumod-uniform-exp-bound
REASON: F₀-conditional uniform inverse moments with energy order p and explicit initial scale and cap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:taumod-uniform-exp-bound#tower
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:taumod-uniform-exp-bound@L15541-L15547
DISPOSITION: NODE lemma:taumod-uniform-exp-bound
REASON: Use the actual and planned inverse estimates and tower, preserving the m=0 and m≥1 distinction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:short-time-det-uniform-bound#intro
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:short-time-det-uniform-bound@L15549-L15549
DISPOSITION: EXCLUDED
REASON: Navigation to the short-window result and its later application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:short-time-det-uniform-bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:short-time-det-uniform-bound@L15551-L15557
DISPOSITION: NODE lemma:short-time-det-uniform-bound
REASON: Maximum over right endpoints within 10δ_step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inverse-time-tail-bound#intro
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inverse-time-tail-bound@L15559-L15559
DISPOSITION: EXCLUDED
REASON: Navigation to the elapsed-time tail bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inverse-time-tail-bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:inverse-time-tail-bound@L15561-L15567
DISPOSITION: NODE lemma:inverse-time-tail-bound
REASON: Lower-tail threshold h>0 and factor h^p m^(−p).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:inverse-time-tail-bound#proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:inverse-time-tail-bound@L15568-L15582
DISPOSITION: NODE lemma:inverse-time-tail-bound, ext:conditional-minkowski, ext:conditional-markov
REASON: Pathwise Cauchy–Schwarz, conditional Minkowski and conditional Markov. The relevant clause of B’s inverse-and-tail maps to this named lemma.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:lemma:short-time-det-uniform-bound#step-maximum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:short-time-det-uniform-bound@L15585-L15600
DISPOSITION: NODE lemma:short-time-det-uniform-bound, ext:conditional-minkowski
REASON: Use inverse order 2p dominated by Q_(4p), and elapsed-time tail at 4p giving the factor δ_step²m⁻²Q_(4p)^(1/(2p)). Sum and retain δ_step^(2p)Q_(4p) after raising to p. This includes A’s step-maximum and B’s corresponding inverse-and-tail step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound#energy-notation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15605-L15609
DISPOSITION: NODE prop:det-time-energy-bound, prop:det-time-energy-bound#restart-index-moments, prop:det-time-energy-bound#original-crossing-moments
REASON: Use the stopped smooth covariant energy at each index m≥0 in all conditional estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound#time-zero
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15610-L15610
DISPOSITION: NODE prop:det-time-energy-bound#time-zero
REASON: Handle the time-zero case that is outside the open-left one-step estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound#restart-construction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15610-L15610
DISPOSITION: NODE prop:det-time-energy-bound#restart-construction, ext:wiener-strong-markov, ext:stopping-time-pasting
REASON: The original #restart alias covers construction, elapsed-window maximum, restarted short-window bound and restarted iteration-index moments. Here paste the stopped times and measurable endpoint states, and obtain the fresh noise law at the successor of the first crossing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound#elapsed-window-maximum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15612-L15613
DISPOSITION: NODE prop:det-time-energy-bound#elapsed-window-maximum
REASON: Use simultaneous pathwise bounds in the relative elapsed-time window, including the endpoint, and a measurable countable maximum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound#restart-short-window
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15612-L15614
DISPOSITION: NODE prop:det-time-energy-bound#restart-short-window
REASON: Moment order 4p for restarted short-window control. A’s restart-short-window and B’s first moment use map here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound#restart-index-moments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15616-L15619
DISPOSITION: NODE prop:det-time-energy-bound#restart-index-moments
REASON: A’s restarted index moment and B’s second moment use. Bound the energy order 16p by restarted input powers 64p.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound#original-crossing-moments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15620-L15624
DISPOSITION: NODE prop:det-time-energy-bound#original-crossing-moments, ext:cond-exp-monotone-convergence
REASON: The original #tower alias, A’s original-crossing-moments and B’s third conditional use map here. Paste the scale estimate and use the original crossing index. A family of conditional versions dominated by the chosen crossing energy versions suffices for the supremum and limsup.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:prop:det-time-energy-bound#short-positive-time
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:det-time-energy-bound@L15624-L15624
DISPOSITION: NODE prop:det-time-energy-bound#short-positive-time
REASON: For 0<t≤3δ_step start the short-window and iteration estimates from zero.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/phase3-det-time-emission
REVIEWER: claude-opus:4bb70036-2913-483b-b88d-a66c921c26d3

ITEM: inv:section:preliminaries
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:preliminaries@L2483-L2483
DISPOSITION: EXCLUDED
REASON: Section navigation. The setting and classical regularity conventions are carried by the relevant statement records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-chi-N
KIND: definition
SOURCE: Yang-Mills_Global.tex#prelim:eq-chi-N@L2485-L2489
DISPOSITION: NODE prelim:eq-chi-N
REASON: Scaled smooth dyadic time partition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:e:small_constants
KIND: display
SOURCE: Yang-Mills_Global.tex#e:small_constants@L2491-L2498
DISPOSITION: NODE e:small_constants
REASON: Local separation of small parameters.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-parameters
KIND: definition
SOURCE: Yang-Mills_Global.tex#prelim:eq-parameters@L2498-L2513
DISPOSITION: NODE prelim:eq-parameters
REASON: Powers defining the local parameters.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-T0
KIND: definition
SOURCE: Yang-Mills_Global.tex#prelim:eq-T0@L2518-L2522
DISPOSITION: NODE prelim:eq-T0
REASON: Local proof time threshold.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:e:constants_global_iteration
KIND: definition
SOURCE: Yang-Mills_Global.tex#e:constants_global_iteration@L2522-L2526
DISPOSITION: NODE e:constants_global_iteration
REASON: Global iteration parameter hierarchy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:section:notations
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:notations@L2528-L2530
DISPOSITION: EXCLUDED
REASON: Section navigation. The setting and classical regularity conventions are carried by the relevant statement records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:dyadic-integers
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:dyadic-integers@L2532-L2534
DISPOSITION: NODE notation:dyadic-integers
REASON: Dyadic frequency indices.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:space-time-indices
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:space-time-indices@L2536-L2538
DISPOSITION: NODE notation:space-time-indices
REASON: Spatial and spacetime index conventions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:higher-derivatives
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:higher-derivatives@L2540-L2546
DISPOSITION: NODE notation:higher-derivatives
REASON: Ordered spatial covariant derivatives.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:space-time-derivatives
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:space-time-derivatives@L2548-L2557
DISPOSITION: NODE notation:space-time-derivatives
REASON: Parabolic order and word norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:wick-products
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:wick-products@L2559-L2562
DISPOSITION: NODE notation:wick-products
REASON: Wick projection onto the prescribed Gaussian chaos.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:notation-Landau-standard-schematic
KIND: definition
SOURCE: Yang-Mills_Global.tex#prelim:notation-Landau-standard-schematic@L2565-L2577
DISPOSITION: EXCLUDED
REASON: Standing notation for finite sums of contractions. The source hypotheses and consuming equations carry the concrete contraction requirements.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:euclidean-heat-kernels
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:euclidean-heat-kernels@L2579-L2586
DISPOSITION: NODE notation:euclidean-heat-kernels
REASON: Scalar Euclidean and periodic heat kernels.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#limits-of-integration
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:notations@L2588-L2595
DISPOSITION: EXCLUDED
REASON: Notation for leaving limits implicit and admissible time ordering. Each estimate records its needed domain.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:norms-forms
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:norms-forms@L2598-L2615
DISPOSITION: NODE notation:norms-forms
REASON: Inner products of forms and flat spatial integration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:covariant-curl
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:covariant-curl@L2618-L2627
DISPOSITION: NODE notation:covariant-curl
REASON: Two-dimensional covariant curl and one-form divergence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:covariant-divergence-two-form
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:covariant-divergence-two-form@L2629-L2634
DISPOSITION: NODE notation:covariant-divergence-two-form
REASON: Covariant codifferential on two-forms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:covariant-hessian
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:covariant-hessian@L2636-L2646
DISPOSITION: NODE notation:covariant-hessian
REASON: Directional covariant Hessian.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:section:geometric-identities
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:geometric-identities@L2649-L2651
DISPOSITION: EXCLUDED
REASON: Section navigation. The setting and classical regularity conventions are carried by the relevant statement records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:def-equivariant
KIND: definition
SOURCE: Yang-Mills_Global.tex#prelim:def-equivariant@L2661-L2666
DISPOSITION: NODE prelim:def-equivariant
REASON: Equivariance between two represented spaces.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#invariant-domain-explanation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:def-equivariant@L2668-L2670
DISPOSITION: EXCLUDED
REASON: Explanatory remarks on equivariance and invariance, with the active predicate recorded at its definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-equivariant
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-equivariant@L2672-L2674
DISPOSITION: NODE prelim:lem-equivariant
REASON: Equivariance of the bracket, action and bilinear contraction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-equivariant-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-equivariant-p1@L2680-L2688
DISPOSITION: NODE prelim:eq-equivariant-p1
REASON: Intertwining the infinitesimal representation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:inner-product-G-equivariant
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:inner-product-G-equivariant@L2702-L2704
DISPOSITION: NODE remark:inner-product-G-equivariant
REASON: Equivariance of the metric pairing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-equivariant-product-rule
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-equivariant-product-rule@L2708-L2718
DISPOSITION: NODE prelim:lem-equivariant-product-rule
REASON: Equivariant covariant chain and product rules.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-equivariant-chain-rule
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-equivariant-chain-rule@L2709-L2713
DISPOSITION: NODE prelim:eq-equivariant-chain-rule
REASON: Covariant chain rule for equivariant maps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-equivariant-product-rule
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-equivariant-product-rule@L2714-L2718
DISPOSITION: NODE prelim:eq-equivariant-product-rule
REASON: Covariant Leibniz rule on equivariant multilinear maps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:product-formula
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:product-formula@L2735-L2740
DISPOSITION: NODE eq:product-formula
REASON: Covariant bracket Leibniz rule.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:cov-laplacian-covd-commutator
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:cov-laplacian-covd-commutator@L2742-L2745
DISPOSITION: NODE eq:cov-laplacian-covd-commutator
REASON: Covariant Laplacian commutator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:cov-heat-operator-covd-commutator
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:cov-heat-operator-covd-commutator@L2742-L2749
DISPOSITION: NODE eq:cov-heat-operator-covd-commutator
REASON: Covariant heat operator commutator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lem:cov-heat-operator-covd-commutator
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lem:cov-heat-operator-covd-commutator@L2742-L2749
DISPOSITION: EXCLUDED
REASON: The proof uses the individual equation or inequality recorded at its consumer. This record contains the encompassing lemma or remark.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:A-YM-GF-drop-term
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:A-YM-GF-drop-term@L2750-L2752
DISPOSITION: NODE remark:A-YM-GF-drop-term
REASON: Cancellation of the time-evolution defect in forward YM.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:bochner
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:bochner@L2767-L2772
DISPOSITION: NODE eq:bochner
REASON: Elliptic metric Bochner identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:parabolic-bochner
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:parabolic-bochner@L2767-L2774
DISPOSITION: NODE eq:parabolic-bochner
REASON: Parabolic metric Bochner identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#bochner-formulas
KIND: lemma
SOURCE: Yang-Mills_Global.tex#eq:bochner@L2767-L2774
DISPOSITION: NODE eq:bochner, eq:parabolic-bochner
REASON: The two Bochner identities have distinct formula records and a shared printed elliptic derivation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-linearization
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-linearization@L2783-L2796
DISPOSITION: EXCLUDED
REASON: The application at L7705 consumes the individual equations, including the curvature change through the proof of equation 3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-linearization-1
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-linearization-1@L2784-L2786
DISPOSITION: NODE prelim:eq-linearization-1
REASON: Change of covariant derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-linearization-2
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-linearization-2@L2784-L2787
DISPOSITION: NODE prelim:eq-linearization-2
REASON: Curvature change under an added connection.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-linearization-3
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-linearization-3@L2784-L2790
DISPOSITION: NODE prelim:eq-linearization-3
REASON: Expanded curvature divergence for a perturbed connection.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-linearization-4
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-linearization-4@L2784-L2791
DISPOSITION: NODE prelim:eq-linearization-4
REASON: Expanded gradient of the covariant divergence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-linearization-5
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-linearization-5@L2784-L2794
DISPOSITION: NODE prelim:eq-linearization-5
REASON: Representation-valued Laplacian perturbation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-linearization-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-linearization-p1@L2806-L2812
DISPOSITION: NODE prelim:eq-linearization-p1
REASON: Linear terms in the curvature-divergence expansion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-linearization-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-linearization-p2@L2806-L2812
DISPOSITION: NODE prelim:eq-linearization-p2
REASON: Quadratic and cubic curvature-divergence terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:curl-ibp-identity
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:curl-ibp-identity@L2842-L2847
DISPOSITION: NODE lemma:curl-ibp-identity
REASON: Covariant curl and two-form codifferential pairing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-Hessian-identity
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-Hessian-identity@L2856-L2873
DISPOSITION: NODE prelim:lem-Hessian-identity
REASON: Two forms of the Yang–Mills Hessian identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:e:prelim:lem-Hessian-identity-1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:prelim:lem-Hessian-identity-1@L2857-L2864
DISPOSITION: NODE e:prelim:lem-Hessian-identity-1
REASON: Hessian identity in covariant gradient form.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:e:prelim:lem-Hessian-identity-2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:prelim:lem-Hessian-identity-2@L2865-L2872
DISPOSITION: NODE e:prelim:lem-Hessian-identity-2
REASON: Hessian identity in curvature one-form heat form.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:section:identities-YM-gradient-flow
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:identities-YM-gradient-flow@L2903-L2905
DISPOSITION: EXCLUDED
REASON: Section navigation. The setting and classical regularity conventions are carried by the relevant statement records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:e:YMheat
KIND: definition
SOURCE: Yang-Mills_Global.tex#e:YMheat@L2905-L2909
DISPOSITION: NODE e:YMheat
REASON: Temporal-gauge forward Yang–Mills flow equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#fully-covariant-background-citations
KIND: citation
SOURCE: Yang-Mills_Global.tex#e:YMheat@L2905-L2905
DISPOSITION: EXCLUDED
REASON: Oh2014 and Oh2015 motivate the spacetime formulation. The local equations and gauge transformation have their own source evidence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:YM-heat-flow-fully-covariant
KIND: definition
SOURCE: Yang-Mills_Global.tex#eq:YM-heat-flow-fully-covariant@L2909-L2913
DISPOSITION: NODE eq:YM-heat-flow-fully-covariant
REASON: Spacetime-covariant Yang–Mills gradient flow equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:fully-covariant-A-0
KIND: definition
SOURCE: Yang-Mills_Global.tex#eq:fully-covariant-A-0@L2909-L2913
DISPOSITION: NODE eq:fully-covariant-A-0
REASON: Temporal gauge condition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:e:YMheat#temporal-gauge-recovery
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#e:YMheat@L2916-L2936
DISPOSITION: NODE e:YMheat#temporal-gauge-recovery
REASON: Recover temporal gauge from the DeTurck flow.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:e:YMheat#gauge-time-component
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#e:YMheat@L2924-L2928
DISPOSITION: NODE e:YMheat#gauge-time-component
REASON: Gauge transformation of the time component.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:g-act-higgs-evolution
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:g-act-higgs-evolution@L2938-L2953
DISPOSITION: NODE eq:g-act-higgs-evolution
REASON: Forced Higgs heat equation under time-dependent gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:def:YM-connection
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:YM-connection@L2956-L2962
DISPOSITION: EXCLUDED
REASON: L5479 and L5563 explicitly identify the stationary exact-model branch as optional for later arguments. The perturbation estimate uses its own hypotheses and the individual radial–angular identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:YM-connection-2D
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:YM-connection-2D@L2964-L2970
DISPOSITION: EXCLUDED
REASON: L5479 and L5563 explicitly identify the stationary exact-model branch as optional for later arguments. The perturbation estimate uses its own hypotheses and the individual radial–angular identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:bianchi
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:bianchi@L2973-L2977
DISPOSITION: NODE eq:bianchi
REASON: Spacetime Bianchi identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:YM-gradient-flow-covariant-divergence-free
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:YM-gradient-flow-covariant-divergence-free@L2983-L2987
DISPOSITION: NODE lemma:YM-gradient-flow-covariant-divergence-free
REASON: Covariant divergence of the forward flow velocity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:curvature-equation
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:curvature-equation@L2997-L3005
DISPOSITION: NODE lemma:curvature-equation
REASON: Curvature heat equation and its two-dimensional homogeneous case.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:equations-for-higher-derivatives
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:equations-for-higher-derivatives@L3019-L3035
DISPOSITION: NODE lemma:equations-for-higher-derivatives
REASON: Ordered spatial heat commutators under forward and backward YM.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:higher-derivatives-equation-with-ad-F-term
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:higher-derivatives-equation-with-ad-F-term@L3036-L3057
DISPOSITION: NODE remark:higher-derivatives-equation-with-ad-F-term
REASON: Higher differentiated heat equations with curvature forcing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-space-time-derivatives-covariant-heat
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-space-time-derivatives-covariant-heat@L3072-L3088
DISPOSITION: NODE prelim:lem-space-time-derivatives-covariant-heat
REASON: Spatial representation of parabolic derivatives.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-space-time-derivatives-covariant-heat-evoleq
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-space-time-derivatives-covariant-heat-evoleq@L3073-L3077
DISPOSITION: NODE prelim:eq-space-time-derivatives-covariant-heat-evoleq
REASON: Represented heat equation with schematic curvature potential.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-space-time-derivatives-covariant-heat-identity
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-space-time-derivatives-covariant-heat-identity@L3078-L3087
DISPOSITION: NODE prelim:eq-space-time-derivatives-covariant-heat-identity
REASON: Eliminate time derivatives in parabolic covariant words.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:heat-temporal-commutator
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:heat-temporal-commutator@L3093-L3096
DISPOSITION: NODE eq:heat-temporal-commutator
REASON: Time-covariant derivative and heat commutator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:curl-equation
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:curl-equation@L3102-L3118
DISPOSITION: NODE lemma:curl-equation
REASON: Covariant exterior derivative and dimension-two curl equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:curl-equation#component
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:curl-equation@L3103-L3113
DISPOSITION: NODE lemma:curl-equation#component
REASON: Heat equation of the covariant exterior derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:curl-equation#two-dimensional
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:curl-equation@L3114-L3117
DISPOSITION: NODE lemma:curl-equation#two-dimensional
REASON: Two-dimensional forced curl equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:external:Oh2015#gradient-diamagnetic
KIND: external
SOURCE: Yang-Mills_Global.tex#prelim:lem-diamagnetic@L3147-L3147
DISPOSITION: NODE external:Oh2015#gradient-diamagnetic
REASON: Covariant spatial diamagnetic inequality is used at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:external:Oh2015#parabolic-diamagnetic
KIND: external
SOURCE: Yang-Mills_Global.tex#prelim:lem-diamagnetic@L3147-L3147
DISPOSITION: NODE external:Oh2015#parabolic-diamagnetic
REASON: Covariant parabolic diamagnetic inequality is used at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-diamagnetic
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-diamagnetic@L3149-L3163
DISPOSITION: NODE prelim:lem-diamagnetic
REASON: Spatial and parabolic diamagnetic inequalities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:gradient-diamagnetic
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:gradient-diamagnetic@L3150-L3154
DISPOSITION: NODE eq:gradient-diamagnetic
REASON: Distributional covariant gradient domination.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:parabolic-diamagnetic
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:parabolic-diamagnetic@L3155-L3162
DISPOSITION: NODE eq:parabolic-diamagnetic
REASON: Distributional parabolic diamagnetic inequality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:curvature-subsolution-heat-equation
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:curvature-subsolution-heat-equation@L3165-L3167
DISPOSITION: NODE remark:curvature-subsolution-heat-equation
REASON: Curvature magnitude is a heat subsolution in dimension two.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:section:parallel-transport
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:parallel-transport@L3170-L3175
DISPOSITION: EXCLUDED
REASON: Section navigation. The setting and classical regularity conventions are carried by the relevant statement records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#transport-classical-background
KIND: citation
SOURCE: Yang-Mills_Global.tex#def:parallel-transport@L3173-L3173
DISPOSITION: EXCLUDED
REASON: BGV2004 §1 is textbook context. The invoked transport existence and uniqueness is recorded at L3236.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:def:parallel-transport
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:parallel-transport@L3177-L3192
DISPOSITION: NODE def:parallel-transport
REASON: Based spacetime ray parallel transport.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:pt-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-equation@L3182-L3191
DISPOSITION: NODE eq:pt-equation
REASON: Based ray covariant transport equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:notation:parallel-transport-genV
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:parallel-transport-genV@L3194-L3196
DISPOSITION: EXCLUDED
REASON: Interpretive transport notation or comparison with a literature convention. Root arguments use the concrete transport and induced action identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:parallel-transport
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:parallel-transport@L3199-L3232
DISPOSITION: EXCLUDED
REASON: The proof uses the individual equation or inequality recorded at its consumer. This record contains the encompassing lemma or remark.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:pt-geometry
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:pt-geometry@L3202-L3202
DISPOSITION: EXCLUDED
REASON: Interpretive transport notation or comparison with a literature convention. Root arguments use the concrete transport and induced action identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:A-constant-in-time-ptA-constant-in-time
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:A-constant-in-time-ptA-constant-in-time@L3206-L3210
DISPOSITION: EXCLUDED
REASON: L5479 and L5563 explicitly identify the stationary exact-model branch as optional for later arguments. The perturbation estimate uses its own hypotheses and the individual radial–angular identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:pt-isometry
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:pt-isometry@L3212-L3212
DISPOSITION: NODE remark:pt-isometry
REASON: Orthogonal transport along the ray.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:pt-inverse
KIND: claim
SOURCE: Yang-Mills_Global.tex#remark:pt-inverse@L3214-L3216
DISPOSITION: NODE remark:pt-inverse
REASON: Adjoint and inverse transport.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:covd-pt-inverse-def
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covd-pt-inverse-def@L3214-L3217
DISPOSITION: NODE eq:covd-pt-inverse-def
REASON: Connection action on inverse transport.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:covd-pt-inverse
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covd-pt-inverse@L3218-L3225
DISPOSITION: NODE eq:covd-pt-inverse
REASON: Covariant derivative of inverse transport.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:pt-inverse-parallel
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-inverse-parallel@L3226-L3229
DISPOSITION: NODE eq:pt-inverse-parallel
REASON: Inverse transport is parallel in the dual convention.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:pt-explicit-ode
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:pt-explicit-ode@L3236-L3239
DISPOSITION: NODE eq:pt-explicit-ode
REASON: Left-action matrix ODE constructing transport.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:ext:linear-transport-ode
KIND: external
SOURCE: Yang-Mills_Global.tex#eq:pt-explicit-ode@L3236-L3246
DISPOSITION: NODE ext:linear-transport-ode
REASON: Classical based represented transport ODE is used at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:def:parallel-transport#adjoint-ode
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#def:parallel-transport@L3248-L3254
DISPOSITION: EXCLUDED
REASON: Interpretive transport notation or comparison with a literature convention. Root arguments use the concrete transport and induced action identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#transport-alt-convention-sources
KIND: citation
SOURCE: Yang-Mills_Global.tex#def:parallel-transport@L3248-L3254
DISPOSITION: EXCLUDED
REASON: Interpretive transport notation or comparison with a literature convention. Root arguments use the concrete transport and induced action identities.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:def:parallel-transport#two-point
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:parallel-transport@L3256-L3260
DISPOSITION: NODE def:parallel-transport#two-point
REASON: Transport between two points on the same based ray.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:transport-lemma
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:transport-lemma@L3262-L3268
DISPOSITION: NODE lemma:transport-lemma
REASON: Transported fundamental theorem of calculus.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#transport-interpretation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:transport-lemma@L3269-L3275
DISPOSITION: EXCLUDED
REASON: Explains the source and target fibers. The two-point transport and pulled-back derivative supply the active proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:transport-lemma#pulled-back-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:transport-lemma@L3277-L3281
DISPOSITION: NODE lemma:transport-lemma#pulled-back-derivative
REASON: Differentiate the section pulled back to the source fiber.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#covariance-intro-heading
KIND: heading
SOURCE: Yang-Mills_Global.tex#prelim:def-Casimir-induced@L3292-L3301
DISPOSITION: EXCLUDED
REASON: Section navigation and restatement of the represented action convention.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-Casimir
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-Casimir@L3303-L3307
DISPOSITION: NODE prelim:eq-Casimir
REASON: Covariance tensors of the two representation spaces.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:def-Casimir-induced
KIND: definition
SOURCE: Yang-Mills_Global.tex#prelim:def-Casimir-induced@L3303-L3319
DISPOSITION: NODE prelim:def-Casimir-induced
REASON: The four basis-indexed Casimir maps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-Casimir-induced-1
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-Casimir-induced-1@L3308-L3313
DISPOSITION: NODE prelim:eq-Casimir-induced-1
REASON: Two contractions to adjoint-valued endomorphisms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-Casimir-induced-2
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-Casimir-induced-2@L3308-L3317
DISPOSITION: NODE prelim:eq-Casimir-induced-2
REASON: Two contractions to representation-valued endomorphisms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#casimir-alternate-notation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:def-Casimir-induced@L3320-L3321
DISPOSITION: EXCLUDED
REASON: The BC23 Killing-map comparison is a naming aside. The source contractions retain their independent carriers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-G-covariance
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-G-covariance@L3324-L3326
DISPOSITION: NODE prelim:lem-G-covariance
REASON: Gauge covariance of the four Casimir maps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-G-covariance#basis-contraction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:lem-G-covariance@L3329-L3337
DISPOSITION: NODE prelim:lem-G-covariance#basis-contraction
REASON: Invariant contraction under an orthogonal change of basis.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:ex:su_n_case
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#ex:su_n_case@L3342-L3388
DISPOSITION: EXCLUDED
REASON: Illustrative specialization to SU(N) with real carrier and unnormalized trace, outside the general Casimir argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-sum-ONB
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-sum-ONB@L3369-L3371
DISPOSITION: EXCLUDED
REASON: Example-specific identity for the SU(N) bases, with no general-case consumer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-identity-Casrhog
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-identity-Casrhog@L3390-L3395
DISPOSITION: NODE prelim:lem-identity-Casrhog
REASON: Contracted representation identity for the Higgs counterterm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:section:harmonic-analysis
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:harmonic-analysis@L3410-L3412
DISPOSITION: EXCLUDED
REASON: Section navigation. The setting and classical regularity conventions are carried by the relevant statement records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:def:Holder-space
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:Holder-space@L3414-L3416
DISPOSITION: NODE def:Holder-space
REASON: Little Besov–Hölder spatial spaces.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:ext:classical-torus-gns
KIND: external
SOURCE: Yang-Mills_Global.tex#prelim:lem-GNS@L3418-L3418
DISPOSITION: NODE ext:classical-torus-gns
REASON: Scalar GNS on the flat two-torus is used at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-GNS
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-GNS@L3420-L3426
DISPOSITION: NODE prelim:lem-GNS
REASON: Connection-uniform Gagliardo–Nirenberg–Sobolev estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#endpoint-euclidean-precedent
KIND: citation
SOURCE: Yang-Mills_Global.tex#lemma:endpoint-strichartz@L3428-L3428
DISPOSITION: EXCLUDED
REASON: Tao's Euclidean estimate is precedent. The periodic endpoint proof is printed at L3440–3462.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:endpoint-strichartz
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:endpoint-strichartz@L3430-L3439
DISPOSITION: NODE lemma:endpoint-strichartz
REASON: Scalar homogeneous heat endpoint on the two-torus.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:endpoint-strichartz#semigroup-duality
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:endpoint-strichartz@L3440-L3452
DISPOSITION: NODE lemma:endpoint-strichartz#semigroup-duality
REASON: Reduce to the dual semigroup bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:endpoint-strichartz#triangular-time-estimate
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:endpoint-strichartz@L3453-L3459
DISPOSITION: NODE lemma:endpoint-strichartz#triangular-time-estimate
REASON: Bound the ordered-time semigroup integral.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:eq:heat-monotonicity
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:heat-monotonicity@L3464-L3467
DISPOSITION: NODE eq:heat-monotonicity
REASON: Heat energy loss equals twice the gradient dissipation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:strichartz-estimate-using-decrease
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:strichartz-estimate-using-decrease@L3470-L3483
DISPOSITION: NODE lemma:strichartz-estimate-using-decrease
REASON: Heat-subsolution endpoint from L² energy decrease.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:strichartz-estimate-using-decrease#comparison
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:strichartz-estimate-using-decrease@L3485-L3485
DISPOSITION: NODE lemma:strichartz-estimate-using-decrease#comparison
REASON: Dominate the nonnegative subsolution by homogeneous heat.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:strichartz-estimate-using-decrease#low-frequency
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:strichartz-estimate-using-decrease@L3485-L3500
DISPOSITION: NODE lemma:strichartz-estimate-using-decrease#low-frequency
REASON: Low-frequency heat estimate and logarithmic cost.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:external:BCD2011#bernstein
KIND: external
SOURCE: Yang-Mills_Global.tex#lemma:strichartz-estimate-using-decrease@L3485-L3488
DISPOSITION: NODE external:BCD2011#bernstein
REASON: Bernstein estimate on a dyadic spatial block is used at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:strichartz-estimate-using-decrease#high-frequency
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:strichartz-estimate-using-decrease@L3502-L3519
DISPOSITION: NODE lemma:strichartz-estimate-using-decrease#high-frequency
REASON: High-frequency heat estimate and endpoint decay.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:external:BCD2011#frequency-heat-decay
KIND: external
SOURCE: Yang-Mills_Global.tex#lemma:strichartz-estimate-using-decrease@L3506-L3508
DISPOSITION: NODE external:BCD2011#frequency-heat-decay
REASON: Exponential linear heat decay at high spatial frequencies is used at this source site.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:euclidean-heat-kernel-gradient-torus
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:euclidean-heat-kernel-gradient-torus@L3522-L3527
DISPOSITION: NODE lemma:euclidean-heat-kernel-gradient-torus
REASON: Local gradient of the logarithm of periodic heat kernel.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:euclidean-heat-kernel-gradient-torus#image-formula
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:euclidean-heat-kernel-gradient-torus@L3528-L3538
DISPOSITION: NODE lemma:euclidean-heat-kernel-gradient-torus#image-formula
REASON: Differentiate the periodic Gaussian sum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:lemma:euclidean-heat-kernel-gradient-torus#image-tail
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:euclidean-heat-kernel-gradient-torus@L3539-L3548
DISPOSITION: NODE lemma:euclidean-heat-kernel-gradient-torus#image-tail
REASON: Exponential separation of the nonzero periodic images.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:def:temporal-regularity-space
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:temporal-regularity-space@L3567-L3577
DISPOSITION: NODE def:temporal-regularity-space
REASON: Temporal Hölder norms and negative-order primitives.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:def:temporal-regularity-space#primitive
KIND: claim
SOURCE: Yang-Mills_Global.tex#def:temporal-regularity-space@L3579-L3581
DISPOSITION: EXCLUDED
REASON: The proof uses the individual equation or inequality recorded at its consumer. This record contains the encompassing lemma or remark.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#young-sewing
KIND: citation
SOURCE: Yang-Mills_Global.tex#prelim:lem-product-temporal@L3584-L3585
DISPOSITION: NODE ext:young-sewing, prelim:lem-product-temporal
REASON: Reuse the existing sewing leaf for the smooth temporal product application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-product-temporal
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-product-temporal@L3587-L3592
DISPOSITION: NODE prelim:lem-product-temporal
REASON: Temporal product by Young integration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-time-localization
KIND: lemma
SOURCE: Yang-Mills_Global.tex#prelim:lem-time-localization@L3598-L3604
DISPOSITION: NODE prelim:lem-time-localization
REASON: Time localization for nonpositive Hölder exponents.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-time-localization
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-time-localization@L3600-L3603
DISPOSITION: NODE prelim:eq-time-localization
REASON: Scaled time localization bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-time-localization-e0
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-time-localization-e0@L3607-L3611
DISPOSITION: NODE prelim:eq-time-localization-e0
REASON: Time growth of the zero-based primitive.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:lem-time-localization#primitive-product
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:lem-time-localization@L3612-L3616
DISPOSITION: NODE prelim:lem-time-localization#primitive-product
REASON: Integration by parts for the cutoff primitive.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-time-localization-e1
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-time-localization-e1@L3618-L3619
DISPOSITION: NODE prelim:eq-time-localization-e1
REASON: Product of scaled cutoff and primitive.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:prelim:eq-time-localization-e2
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-time-localization-e2@L3620-L3621
DISPOSITION: NODE prelim:eq-time-localization-e2
REASON: Primitive of the differentiated scaled cutoff.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:preliminaries#temporal-localization-omitted-endpoints
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:lem-time-localization@L3623-L3624
DISPOSITION: NODE prelim:eq-time-localization-e1, prelim:eq-time-localization-e2
REASON: The printed endpoint interpolation reduction leaves the support and endpoint estimates as explicit source gaps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/preliminaries
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:defn:final_timestep
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:final_timestep@L14133-L14162
DISPOSITION: NODE defn:final_timestep
REASON: Half-step trigger and modified endpoint split.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:taumod_rare_event#unrestricted-transfer-moments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:taumod_rare_event@L15025-L15029
DISPOSITION: NODE le:taumod_rare_event#unrestricted-transfer-moments
REASON: Polynomial Gaussian moments of the unrestricted midpoint transfer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:rmk:decay_mechanism_m_step_application
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#rmk:decay_mechanism_m_step_application@L14124-L14131
DISPOSITION: NODE rmk:decay_mechanism_m_step_application
REASON: Fix the near-Yang–Mills decrease and curvature threshold constants.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:section:decay-estimates-in-expectation
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:decay-estimates-in-expectation@L14119-L14123
DISPOSITION: EXCLUDED
REASON: Section heading and motivation for the modified step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:fig:iteration_scheme_mod_small_decrease
KIND: heading
SOURCE: Yang-Mills_Global.tex#fig:iteration_scheme_mod_small_decrease@L14271-L14271
DISPOSITION: EXCLUDED
REASON: Illustrates the construction without adding a proof claim.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:fig:iteration_scheme_mod_large_decrease
KIND: heading
SOURCE: Yang-Mills_Global.tex#fig:iteration_scheme_mod_large_decrease@L14286-L14286
DISPOSITION: EXCLUDED
REASON: Illustrates the construction without adding a proof claim.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:fig:iteration_scheme_mod
KIND: heading
SOURCE: Yang-Mills_Global.tex#fig:iteration_scheme_mod@L14293-L14293
DISPOSITION: EXCLUDED
REASON: Illustrates the construction without adding a proof claim.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:iteration_deterministic_bounds_iteration_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration_mod@L14492-L14505
DISPOSITION: NODE pr:expansion_iteration_mod
REASON: Four-term energy inequality along the actual modified iteration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:iteration_deterministic_bounds_iteration1_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration1_mod@L14496-L14497
DISPOSITION: NODE pr:expansion_iteration_mod
REASON: Actual first-group curl square with the exact branch-selected linear fields.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:iteration_deterministic_bounds_iteration2_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration2_mod@L14498-L14499
DISPOSITION: NODE pr:expansion_iteration_mod
REASON: Actual first-group curvature–curl pairing with the exact branch-selected linear fields.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:iteration_deterministic_bounds_iteration3_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration3_mod@L14500-L14501
DISPOSITION: NODE pr:expansion_iteration_mod
REASON: Actual first-group curvature–bracket pairing with the exact branch-selected linear fields.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:iteration_deterministic_bounds_iteration4_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration4_mod@L14503-L14504
DISPOSITION: NODE pr:expansion_iteration_mod
REASON: Actual first-group weighted Higgs pairing with the exact branch-selected linear fields.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:smoothed_lollipop_addition_expansion
KIND: display
SOURCE: Yang-Mills_Global.tex#e:smoothed_lollipop_addition_expansion@L14530-L14550
DISPOSITION: NODE le:smoothed_lollipop_addition_expansion
REASON: Three-term expansion of the curvature effect of the transfer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:smoothed_lollipop_addition_expansion1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:smoothed_lollipop_addition_expansion1@L14535-L14541
DISPOSITION: NODE le:smoothed_lollipop_addition_expansion
REASON: Definition of the transfer group's signed curvature–bracket term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:smoothed_lollipop_addition_expansion2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:smoothed_lollipop_addition_expansion2@L14542-L14546
DISPOSITION: NODE le:smoothed_lollipop_addition_expansion
REASON: Definition of the transfer group's signed curvature–curl term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:smoothed_lollipop_addition_expansion3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:smoothed_lollipop_addition_expansion3@L14547-L14549
DISPOSITION: NODE le:smoothed_lollipop_addition_expansion
REASON: Definition of the transfer group's positive curl square term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:smoothed_out_lollipop
KIND: display
SOURCE: Yang-Mills_Global.tex#e:smoothed_out_lollipop@L14562-L14566
DISPOSITION: NODE e:smoothed_lollipop_bound
REASON: Exact transferred field smoothed across the positive second half.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:unstablepart_curvature3_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:unstablepart_curvature3_mid@L14852-L14856
DISPOSITION: NODE pr:itobjectsmod_expectation#curl-square
REASON: Split the curl square into the B curl and deterministic connection correction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:main_iteration_first_step
KIND: display
SOURCE: Yang-Mills_Global.tex#e:main_iteration_first_step@L14891-L14901
DISPOSITION: NODE pr:main_iteration#drift
REASON: Actual deterministic inequality and the active contribution before splitting drift and fluctuation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod1@L15113-L15126
DISPOSITION: NODE le:itobjects1_fluctuations#forecast
REASON: Four fixed-history starred terms for the first group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod1_1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod1_1@L15117-L15118
DISPOSITION: NODE le:itobjects1_fluctuations#forecast
REASON: Conditional moment input for the forecast curl square term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod1_2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod1_2@L15119-L15120
DISPOSITION: NODE le:itobjects1_fluctuations#forecast
REASON: Conditional moment input for the forecast signed curvature–curl term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod1_3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod1_3@L15121-L15122
DISPOSITION: NODE le:itobjects1_fluctuations#forecast
REASON: Conditional moment input for the forecast signed curvature–bracket term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod1_4
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod1_4@L15124-L15125
DISPOSITION: NODE le:itobjects1_fluctuations#forecast
REASON: Conditional moment input for the forecast weighted absolute Higgs term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod_1_rare
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod_1_rare@L15129-L15134
DISPOSITION: NODE le:itobjects1_fluctuations#rare-forecast-difference
REASON: Unrestricted forecast moment on the complement of agreement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod_1_rare_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod_1_rare_mid@L15135-L15141
DISPOSITION: NODE le:itobjects1_fluctuations#rare-forecast-difference
REASON: Three rare branches and correct conditioning histories.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjects1_fluctuations1_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjects1_fluctuations1_mid@L15173-L15177
DISPOSITION: NODE le:itobjects1_fluctuations#forecast
REASON: Centered first-group forecast moment before restoring the agreement indicator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjects1_fluctuations2_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjects1_fluctuations2_mid@L15178-L15182
DISPOSITION: NODE le:itobjects1_fluctuations#high-moment-truncation
REASON: Conditional positive-excess bound under the partial history.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjects2_fluctuations#centered-curl
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:itobjects2_fluctuations@L15283-L15293
DISPOSITION: NODE le:itobjects2_fluctuations#centered-curl
REASON: Center the transferred curl square including the deterministic connection terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjects2_fluctuations#centered-remaining
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:itobjects2_fluctuations@L15272-L15282
DISPOSITION: NODE le:itobjects2_fluctuations#centered-remaining
REASON: Center the transferred bracket and curvature–curl terms on the planned slab.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjects2_fluctuations#completion-and-cap
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:itobjects2_fluctuations@L15256-L15268
DISPOSITION: NODE le:itobjects2_fluctuations#completion-and-cap
REASON: Control completed-step indicator corrections and the integer-cap case.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjects2_fluctuations
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:itobjects2_fluctuations@L15239-L15254
DISPOSITION: NODE le:itobjects2_fluctuations
REASON: Centered fluctuation and positive excess of the transferred group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjects2_fluctuations1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjects2_fluctuations1@L15242-L15246
DISPOSITION: NODE le:itobjects2_fluctuations
REASON: Centered absolute transfer moment at current actual history.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjects2_fluctuations2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjects2_fluctuations2@L15247-L15253
DISPOSITION: NODE le:itobjects2_fluctuations
REASON: Positive excess with restricted centering and previous history.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjects2_fluctuations1_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjects2_fluctuations1_mid@L15265-L15269
DISPOSITION: NODE le:itobjects2_fluctuations#centered-curl, le:itobjects2_fluctuations#centered-remaining
REASON: Unrestricted centered bound before restoring the completion indicator.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjectsmod_1_expectation_rare
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:itobjectsmod_1_expectation_rare@L15057-L15064
DISPOSITION: NODE le:itobjectsmod_1_expectation_rare
REASON: The first energy group has bounded conditional moments on bad events.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjectsmod_1_expectation
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:itobjectsmod_1_expectation@L15079-L15088
DISPOSITION: NODE le:itobjectsmod_1_expectation
REASON: Preserve the ordinary one-step coefficient on the modified agreement event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjects1_fluctuations#forecast
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:itobjects1_fluctuations@L15173-L15182
DISPOSITION: NODE le:itobjects1_fluctuations#forecast
REASON: Conditional centered moment of the unrestricted first group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjects1_fluctuations#rare-forecast-difference
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:itobjects1_fluctuations@L15131-L15171
DISPOSITION: NODE le:itobjects1_fluctuations#rare-forecast-difference
REASON: Restore the agreement indicator in the centered first group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjects1_fluctuations#high-moment-truncation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:itobjects1_fluctuations@L15227-L15236
DISPOSITION: NODE le:itobjects1_fluctuations#high-moment-truncation
REASON: Use high centered moments to control a lower-order positive excess.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjects1_fluctuations
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:itobjects1_fluctuations@L15096-L15109
DISPOSITION: NODE le:itobjects1_fluctuations
REASON: Centered fluctuation and positive excess of the modified first group.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod_1_expectation_rare
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod_1_expectation_rare@L15059-L15063
DISPOSITION: NODE le:itobjectsmod_1_expectation_rare
REASON: Rare actual first-group moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod_1_expectation
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod_1_expectation@L15082-L15086
DISPOSITION: NODE le:itobjectsmod_1_expectation
REASON: Mean bound with the unchanged coefficient at partial history.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjects1_fluctuations1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjects1_fluctuations1@L15098-L15103
DISPOSITION: NODE le:itobjects1_fluctuations
REASON: Outer centered first-group conditional moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjects1_fluctuations2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjects1_fluctuations2@L15104-L15108
DISPOSITION: NODE le:itobjects1_fluctuations
REASON: Outer first-group positive excess moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:itobjectsmod_expectation#active-scale-inputs
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:itobjectsmod_expectation@L14758-L14772
DISPOSITION: NODE pr:itobjectsmod_expectation#active-scale-inputs
REASON: Verify the near-Yang–Mills inputs on the next planned interval.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:itobjectsmod_expectation#signed-bracket
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:itobjectsmod_expectation@L14773-L14777
DISPOSITION: NODE pr:itobjectsmod_expectation#signed-bracket
REASON: Compare the signed bracket to its negative smooth-reference expectation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:itobjectsmod_expectation#curvature-curl
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:itobjectsmod_expectation@L14778-L14780
DISPOSITION: NODE pr:itobjectsmod_expectation#curvature-curl
REASON: Bound the absolute terminal curvature–curl pairing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:itobjectsmod_expectation#perturbed-curvature-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:itobjectsmod_expectation@L14857-L14864
DISPOSITION: NODE pr:itobjectsmod_expectation#perturbed-curvature-derivative
REASON: Transfer the spacetime curvature derivative to the rough forecast flow.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:itobjectsmod_expectation#curl-square
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:itobjectsmod_expectation@L14781-L14783
DISPOSITION: NODE pr:itobjectsmod_expectation#curl-square
REASON: Bound the transferred curl square on the fixed planned background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:itobjectsmod_expectation
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:itobjectsmod_expectation@L14745-L14752
DISPOSITION: NODE pr:itobjectsmod_expectation
REASON: Exponentially improved signed drift from the active half-step transfer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:itobjectsmod_2_expectation
KIND: display
SOURCE: Yang-Mills_Global.tex#e:itobjectsmod_2_expectation@L14747-L14751
DISPOSITION: NODE pr:itobjectsmod_expectation
REASON: The enhanced negative conditional mean on the active branch.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:expectation_decay_near_YM_Phicondition
KIND: display
SOURCE: Yang-Mills_Global.tex#e:expectation_decay_near_YM_Phicondition@L14758-L14768
DISPOSITION: NODE pr:itobjectsmod_expectation#active-scale-inputs
REASON: The deterministic time and Higgs condition for the near-YM application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:unstablepart_curvature1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:unstablepart_curvature1@L14774-L14777
DISPOSITION: NODE pr:itobjectsmod_expectation#signed-bracket
REASON: Signed terminal curvature–bracket mean.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:unstablepart_curvature2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:unstablepart_curvature2@L14778-L14780
DISPOSITION: NODE pr:itobjectsmod_expectation#curvature-curl
REASON: Absolute terminal curvature–curl mean.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:unstablepart_curvature3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:unstablepart_curvature3@L14781-L14784
DISPOSITION: NODE pr:itobjectsmod_expectation#curl-square
REASON: Positive transferred curl-square mean.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:Aroughpart_crude_bound_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Aroughpart_crude_bound_mod@L14466-L14470
DISPOSITION: NODE e:Aroughpart_crude_bound_mod
REASON: Modified connection rough endpoint and order-zero remainder bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:phiroughpart_crude_bound_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:phiroughpart_crude_bound_mod@L14466-L14474
DISPOSITION: NODE e:phiroughpart_crude_bound_mod
REASON: Modified Higgs rough endpoint and order-zero remainder bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:smoothed_lollipop_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:smoothed_lollipop_bound@L14589-L14594
DISPOSITION: NODE e:smoothed_lollipop_bound
REASON: Sizes of the transferred midpoint field and its first derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:iteration_basic_bounds_mod#crude-curvature
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:iteration_basic_bounds_mod@L14476-L14484
DISPOSITION: NODE le:iteration_basic_bounds_mod#crude-curvature
REASON: Bound the crude curvature of the modified smooth endpoint.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:two_timesteps_relation_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:two_timesteps_relation_mod@L14475-L14481
DISPOSITION: NODE e:two_timesteps_relation_mod
REASON: Compare the preceding modified duration and new smooth time scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:iteration_basic_bounds_mod
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:iteration_basic_bounds_mod@L14448-L14482
DISPOSITION: NODE le:iteration_basic_bounds_mod
REASON: Planned background and actual stopped endpoint bounds for the modified iteration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:expansion_iteration_mod
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:expansion_iteration_mod@L14489-L14518
DISPOSITION: NODE pr:expansion_iteration_mod
REASON: Ordinary energy expansion along the modified restart data.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:smoothed_lollipop_addition_expansion
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:smoothed_lollipop_addition_expansion@L14526-L14559
DISPOSITION: NODE le:smoothed_lollipop_addition_expansion
REASON: Three additional curvature terms from the midpoint transfer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:smoothed_lollipop_addition_expansion_loose
KIND: display
SOURCE: Yang-Mills_Global.tex#e:smoothed_lollipop_addition_expansion_loose@L14553-L14559
DISPOSITION: NODE le:iteration_basic_bounds_mod#crude-curvature
REASON: Crude curvature bound on the active completed branch.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:iteration_deterministic_bounds_iteration_mod_init
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_iteration_mod_init@L14512-L14517
DISPOSITION: NODE pr:expansion_iteration_mod
REASON: Separate crude initial untransferred energy estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:iteration_F_bounds1_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_F_bounds1_mod@L14450-L14454
DISPOSITION: NODE le:iteration_basic_bounds_mod
REASON: Planned curvature time-weighted pointwise control.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:iteration_F_bounds2_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_F_bounds2_mod@L14456-L14460
DISPOSITION: NODE le:iteration_basic_bounds_mod
REASON: Planned smooth L² curvature control.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:iteration_F_endtime_lowerbound_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_F_endtime_lowerbound_mod@L14461-L14465
DISPOSITION: NODE e:iteration_F_endtime_lowerbound_mod
REASON: Planned integrated smooth curvature derivative control.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:Aroughpart_crude_bound_mod#display
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Aroughpart_crude_bound_mod@L14466-L14470
DISPOSITION: NODE e:Aroughpart_crude_bound_mod
REASON: Connection endpoint rough and linear norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:phiroughpart_crude_bound_mod#display
KIND: display
SOURCE: Yang-Mills_Global.tex#e:phiroughpart_crude_bound_mod@L14471-L14474
DISPOSITION: NODE e:phiroughpart_crude_bound_mod
REASON: Higgs endpoint rough and linear norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:defn:final_timestep#trigger
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:final_timestep@L14135-L14147
DISPOSITION: NODE defn:final_timestep#trigger
REASON: Choose the deterministic planned auxiliary half-step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:taumod_rare_event#unrestricted-forecast
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:taumod_rare_event@L15025-L15029
DISPOSITION: NODE le:taumod_rare_event#unrestricted-forecast
REASON: Polynomial energy moments for the unrestricted modified forecast.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:taumod_rare_event#inverse-disagreement
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:taumod_rare_event@L14978-L14984
DISPOSITION: NODE le:taumod_rare_event#inverse-disagreement
REASON: Control inverse-duration powers on the three rare disagreements.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:taumod_rare_event#integer-cap
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:taumod_rare_event@L14985-L14989
DISPOSITION: NODE le:taumod_rare_event#integer-cap
REASON: Control the inverse time term selected by the integer cap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:taumod_rare_event
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:taumod_rare_event@L14978-L14995
DISPOSITION: NODE le:taumod_rare_event
REASON: Rare inverse-duration errors and admissibility-index moments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:taumod_rare_event1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:taumod_rare_event1@L14980-L14984
DISPOSITION: NODE le:taumod_rare_event#inverse-disagreement
REASON: Conditional inverse-power comparison estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:taumod_rare_event2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:taumod_rare_event2@L14985-L14989
DISPOSITION: NODE le:taumod_rare_event#integer-cap
REASON: Conditional moment on the active integer-cap branch.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:taumod_rare_event_mid1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:taumod_rare_event_mid1@L15000-L15002
DISPOSITION: NODE le:taumod_rare_event#inverse-disagreement
REASON: Prior-stop exceptional inverse time expectation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:taumod_rare_event_mid2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:taumod_rare_event_mid2@L15003-L15005
DISPOSITION: NODE le:taumod_rare_event#inverse-disagreement
REASON: Prior completed step with differing index contribution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:remainder_estimate_mod
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:remainder_estimate_mod@L14393-L14406
DISPOSITION: NODE le:remainder_estimate_mod
REASON: Endpoint remainders after the modified smooth connection transfer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:linear_mod_conditional_moments#completed
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:linear_mod_conditional_moments@L14712-L14719
DISPOSITION: NODE le:linear_mod_conditional_moments#completed
REASON: Fixed-time conditional linear moments on full completion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:linear_mod_conditional_moments#shortened
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:linear_mod_conditional_moments@L14712-L14719
DISPOSITION: NODE le:linear_mod_conditional_moments#shortened
REASON: Uniform moments for shortened previous steps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:linear_mod_conditional_moments
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:linear_mod_conditional_moments@L14712-L14719
DISPOSITION: NODE le:linear_mod_conditional_moments
REASON: Conditional pth moments of both endpoint linear norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:Decmod_rare_event
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:Decmod_rare_event@L14956-L14963
DISPOSITION: NODE le:Decmod_rare_event
REASON: Conditional difference of actual and planned deterministic decreases.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:smoothed_lollipop_bound0
KIND: display
SOURCE: Yang-Mills_Global.tex#e:smoothed_lollipop_bound0@L14423-L14430
DISPOSITION: NODE le:remainder_estimate_mod
REASON: Smoothed midpoint field bound with the planned-reference cutoff.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:linear_mod_conditional_moments
KIND: display
SOURCE: Yang-Mills_Global.tex#e:linear_mod_conditional_moments@L14714-L14718
DISPOSITION: NODE le:linear_mod_conditional_moments
REASON: The uniform conditional sum in the modified reference norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:B_Sdet_heat_comparison_application
KIND: display
SOURCE: Yang-Mills_Global.tex#e:B_Sdet_heat_comparison_application@L14723-L14728
DISPOSITION: NODE le:linear_mod_conditional_moments#shortened
REASON: Transfer of the linear norm on the shortened branch.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:Decmod_rare_event
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Decmod_rare_event@L14959-L14963
DISPOSITION: NODE le:Decmod_rare_event
REASON: Uniform conditional moment of the decrease difference.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:defn:star_objects_mod#partial-history
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:star_objects_mod@L14602-L14632
DISPOSITION: NODE defn:star_objects_mod#partial-history
REASON: Freeze the modified forecast with the first-half connection noise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:defn:star_objects_mod
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:star_objects_mod@L14600-L14641
DISPOSITION: NODE defn:star_objects_mod
REASON: Modified forecast and three-part agreement event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:rare_event_decom_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:rare_event_decom_mod@L14643-L14653
DISPOSITION: NODE e:rare_event_decom_mod
REASON: Decompose failure of the modified agreement event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:tau_neq_T_unlikely1_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:tau_neq_T_unlikely1_mod@L14655-L14662
DISPOSITION: NODE e:tau_neq_T_unlikely1_mod
REASON: Conditional rarity of an early stop in the previous whole step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:rare_event_mod#index-excess
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:rare_event_mod@L14673-L14679
DISPOSITION: NODE le:rare_event_mod#index-excess
REASON: Control an excess admissibility index at the partial history.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:rare_event_mod#next-shortened
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:rare_event_mod@L14663-L14671
DISPOSITION: NODE le:rare_event_mod#next-shortened
REASON: Control the next early stop on agreement of previous duration and index.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:rare_event_mod
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:rare_event_mod@L14655-L14680
DISPOSITION: EXCLUDED
REASON: The consumer proofs use the individual shortening and index-excess tails at their specific filtrations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:tau_neq_T_unlikely2_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:tau_neq_T_unlikely2_mod@L14663-L14671
DISPOSITION: NODE le:rare_event_mod#next-shortened
REASON: Conditional tail on prior duration and index agreement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:tau_neq_L_unlikely_mod
KIND: display
SOURCE: Yang-Mills_Global.tex#e:tau_neq_L_unlikely_mod@L14673-L14679
DISPOSITION: NODE le:rare_event_mod#index-excess
REASON: Conditional rarity of the index excess after full completion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:defn:time_steps_mod#partial-history
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:star_objects_mod@L14602-L14632
DISPOSITION: NODE defn:star_objects_mod#partial-history
REASON: Normalize the alternate parent ID for the partial-history construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:rare_event_mod#three-events
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:rare_event_mod@L14643-L14710
DISPOSITION: NODE e:rare_event_decom_mod
REASON: Split failed agreement by the three distinct histories.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:main_iteration#drift
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:main_iteration@L14314-L14319
DISPOSITION: NODE pr:main_iteration#drift
REASON: Predictable drift after splitting the modified one-step inequality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:main_iteration#fluctuation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:main_iteration@L14320-L14324
DISPOSITION: NODE pr:main_iteration#fluctuation
REASON: Conditional positive excess of the modified fluctuation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:main_iteration#initial
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:main_iteration@L14325-L14330
DISPOSITION: NODE e:main_iteration_fluct_init
REASON: Conditional energy moment on the first modified step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:main_iteration
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:main_iteration@L14314-L14331
DISPOSITION: NODE pr:main_iteration
REASON: Modified one-step energy recurrence and conditional moment bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:Lmod_expectation_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Lmod_expectation_bound@L14990-L14994
DISPOSITION: NODE e:Lmod_expectation_bound
REASON: Moment of the actual modified admissibility index.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:Alinmod_defn
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Alinmod_defn@L14237-L14245
DISPOSITION: NODE defn:time_steps_mod#next-state
REASON: Branch-selected connection linear field.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:Lmod_m_lower_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Lmod_m_lower_bound@L14251-L14256
DISPOSITION: NODE defn:time_steps_mod#next-state
REASON: Least-integer lower bound using the modified endpoint energy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:main_iteration_fluct
KIND: display
SOURCE: Yang-Mills_Global.tex#e:main_iteration_fluct@L14320-L14324
DISPOSITION: NODE pr:main_iteration#fluctuation
REASON: Uniform conditional pth moment of the fluctuation's positive excess.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:main_iteration_fluct_init
KIND: display
SOURCE: Yang-Mills_Global.tex#e:main_iteration_fluct_init@L14325-L14330
DISPOSITION: NODE e:main_iteration_fluct_init
REASON: Separate initial-step pth energy moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:e:main_iteration_drift
KIND: display
SOURCE: Yang-Mills_Global.tex#e:main_iteration_drift@L14917-L14921
DISPOSITION: NODE pr:main_iteration#drift
REASON: Predictable negative drift with the original cap-independent threshold.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:defn:time_steps_mod#planned-step
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:time_steps_mod@L14189-L14208
DISPOSITION: NODE defn:time_steps_mod#planned-step
REASON: Plan full and auxiliary durations and deterministic starred objects.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:defn:time_steps_mod#actual-lifetime
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:time_steps_mod@L14224-L14236
DISPOSITION: NODE defn:time_steps_mod#actual-lifetime
REASON: Stop the modified step at the actual full and auxiliary endpoints.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:defn:time_steps_mod#transfer-identity
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:time_steps_mod@L14237-L14250
DISPOSITION: NODE defn:time_steps_mod#transfer-identity
REASON: Identify the modified connection remainder on the completed active branch.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:defn:time_steps_mod#next-state
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#defn:time_steps_mod@L14231-L14257
DISPOSITION: NODE defn:time_steps_mod#next-state
REASON: Choose the modified stopped admissible state and next integer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:defn:time_steps_mod
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:time_steps_mod@L14168-L14258
DISPOSITION: NODE defn:time_steps_mod
REASON: Modified stopped iteration and branch-dependent linear fields.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:lemma:time-step-cond-exp-bd
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:time-step-cond-exp-bd@L14335-L14340
DISPOSITION: NODE lemma:time-step-cond-exp-bd
REASON: Inverse actual duration moments under the preceding stopped history.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:ext:conditional-nonnegative-layer-cake
KIND: external
SOURCE: Yang-Mills_Global.tex#lemma:time-step-cond-exp-bd@L14350-L14358
DISPOSITION: NODE ext:conditional-nonnegative-layer-cake
REASON: Conditional nonnegative layer-cake identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:lemma:taumod-star-det-bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:taumod-star-det-bound@L14363-L14370
DISPOSITION: NODE lemma:taumod-star-det-bound
REASON: Pathwise bound on the inverse planned duration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:scope:constant-step-moment
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#scope:constant-step-moment@L14342-L14348
DISPOSITION: EXCLUDED
REASON: The Gamma-function expression for the inverse-step moment constant. The proof needs its uniform bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:scope:decay-remark
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#scope:decay-remark@L14753-L14755
DISPOSITION: EXCLUDED
REASON: Explains the role of the decay inequality, which has its own record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:scope:modified-time-figure
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#scope:modified-time-figure@L14260-L14294
DISPOSITION: EXCLUDED
REASON: Illustration of the recursion. The substantive definitions and subfigure labels are covered separately.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-modified-time
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:iteration_basic_bounds_mod#shifted-background
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:iteration_basic_bounds_mod@L14483-L14485
DISPOSITION: NODE le:iteration_basic_bounds_mod#shifted-background
REASON: Admissible shifted background for the actual modified step. Retain the modified quantities and the exact history at the source application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-integration
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:pr:expansion_iteration_mod#replacements
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:expansion_iteration_mod@L14519-L14522
DISPOSITION: NODE pr:expansion_iteration_mod#replacements
REASON: Replace the modified rough remainders by the actual selected linear fields. Retain the modified quantities and the exact history at the source application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-integration
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:le:itobjectsmod_1_expectation#deterministic-forecast-bounds
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:itobjectsmod_1_expectation@L15089-L15093
DISPOSITION: NODE le:itobjectsmod_1_expectation#deterministic-forecast-bounds
REASON: Deterministic bounds on the unrestricted modified forecast. Retain the modified quantities and the exact history at the source application.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-integration
REVIEWER: claude-opus:9528e678-64cd-4c16-aa45-eff45140bf60

ITEM: inv:intro:assumption-setup
KIND: definition
SOURCE: Yang-Mills_Global.tex#intro:assumption-setup@L965-L974
DISPOSITION: NODE intro:assumption-setup
REASON: Compact gauge group and orthogonal representation setting.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-standard-Littlewood-Paley
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:eq-standard-Littlewood-Paley@L1875-L1881
DISPOSITION: EXCLUDED
REASON: The source uses the localized quantitative norm and integrated curvature parts. L12917 marks the pointwise lower bound as unnecessary for the proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-sigma-eps-Crho
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:eq-sigma-eps-Crho@L1758-L1763
DISPOSITION: NODE main:eq-sigma-eps-Crho
REASON: The two scalar coefficients in the renormalization terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:intro:eq-bil
KIND: definition
SOURCE: Yang-Mills_Global.tex#intro:eq-bil@L1108-L1112
DISPOSITION: NODE intro:eq-bil
REASON: Representation contraction pairing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:e:YMHF
KIND: display
SOURCE: Yang-Mills_Global.tex#e:YMHF@L1096-L1100
DISPOSITION: NODE e:YMHF
REASON: Temporal-gauge Yang–Mills gradient flow equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:intro:eq-SYMH
KIND: display
SOURCE: Yang-Mills_Global.tex#intro:eq-SYMH@L1116-L1126
DISPOSITION: NODE intro:eq-SYMH
REASON: Formal covariant DeTurck Yang–Mills–Higgs system.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-initial-class
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:eq-initial-class@L1649-L1659
DISPOSITION: NODE main:eq-initial-class
REASON: Initial class with rough connection and scalar heat trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:remark:initial-class-time
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#remark:initial-class-time@L1662-L1675
DISPOSITION: NODE remark:initial-class-time
REASON: Continue an initial-class witness to the unit horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:def-gauge-covariant-approximation-space-time-white-noise
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:def-gauge-covariant-approximation-space-time-white-noise@L1692-L1701
DISPOSITION: NODE main:def-gauge-covariant-approximation-space-time-white-noise
REASON: Gauge-covariant noise regularization by the two kernels.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-SYMH-eps
KIND: display
SOURCE: Yang-Mills_Global.tex#main:eq-SYMH-eps@L1705-L1715
DISPOSITION: NODE main:eq-SYMH-eps
REASON: Regularized covariant Yang–Mills–Higgs initial value equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:def-renormalization-constant
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:def-renormalization-constant@L1758-L1772
DISPOSITION: NODE main:def-renormalization-constant
REASON: Prescribed renormalization endomorphisms for the regularized system.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:def-invnorm
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:def-invnorm@L1928-L1933
DISPOSITION: NODE main:def-invnorm
REASON: Witness formula for the gauge-invariant initial-data norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-invnorm
KIND: display
SOURCE: Yang-Mills_Global.tex#main:eq-invnorm@L1930-L1932
DISPOSITION: NODE main:eq-invnorm
REASON: Exact weighted curvature and scalar initial norm formula.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-xi-zeta-smooth-approximation
KIND: display
SOURCE: Yang-Mills_Global.tex#main:eq-xi-zeta-smooth-approximation@L1694-L1699
DISPOSITION: NODE main:def-gauge-covariant-approximation-space-time-white-noise
REASON: Separate scalar and curvature noise regularization kernels and the common lag cutoff.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-sigma-eps-Crho#coefficients
KIND: display
SOURCE: Yang-Mills_Global.tex#main:eq-sigma-eps-Crho@L1759-L1763
DISPOSITION: NODE main:eq-sigma-eps-Crho
REASON: The two scalar coefficients of the fixed counterterms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-renormalization-operators
KIND: display
SOURCE: Yang-Mills_Global.tex#main:eq-renormalization-operators@L1764-L1769
DISPOSITION: NODE main:def-renormalization-constant
REASON: The exact prescribed endomorphisms on the distinct carriers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:e:defDA
KIND: definition
SOURCE: Yang-Mills_Global.tex#e:defDA@L1052-L1056
DISPOSITION: NODE e:defDA
REASON: Coordinate covariant derivative for the general orthogonal carrier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:intro:eq-curvature-commutator-identity
KIND: display
SOURCE: Yang-Mills_Global.tex#intro:eq-curvature-commutator-identity@L1057-L1065
DISPOSITION: NODE intro:eq-curvature-commutator-identity
REASON: Curvature as the commutator of spatial covariant derivatives.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:intro:def-CG
KIND: definition
SOURCE: Yang-Mills_Global.tex#intro:def-CG@L1066-L1067
DISPOSITION: NODE intro:def-CG
REASON: Gauge group and its little Hölder closure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:intro:eq-gauge-transform
KIND: display
SOURCE: Yang-Mills_Global.tex#intro:eq-gauge-transform@L1066-L1077
DISPOSITION: NODE intro:eq-gauge-transform
REASON: Gauge action on connection and representation fields.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-mcP
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:eq-mcP@L1679-L1685
DISPOSITION: NODE main:eq-mcP
REASON: Class of smooth time cutoff profiles.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-rho-eps
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:eq-rho-eps@L1686-L1689
DISPOSITION: NODE main:eq-rho-eps
REASON: Parabolically scaled time cutoff.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:main:eq-covariant-energy
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:eq-covariant-energy@L1964-L1969
DISPOSITION: NODE main:eq-covariant-energy
REASON: Smooth energy used in the stochastic iteration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-shared-intro
REVIEWER: claude-opus:e962fc3a-e12e-4b47-b83d-a756d2e0f065

ITEM: inv:external:Rad92#smooth-flow
KIND: external
SOURCE: Yang-Mills_Global.tex#external:Rad92#smooth-flow@L1664-L1666
DISPOSITION: NODE external:Rad92#smooth-flow
REASON: Global smooth Yang–Mills flow from a smooth time slice.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:ymgf-approximate-coulomb-gauge
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:ymgf-approximate-coulomb-gauge@L6155-L6172
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge
REASON: Connection and divergence bounds in approximate Coulomb gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:ymgf-B-Linfty-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:ymgf-B-Linfty-estimate@L6166-L6166
DISPOSITION: NODE eq:ymgf-B-Linfty-estimate
REASON: Weighted L∞ connection envelope from the terminal slice.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:ymgf-B-negative-regularity-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:ymgf-B-negative-regularity-estimate@L6167-L6167
DISPOSITION: NODE eq:ymgf-B-negative-regularity-estimate
REASON: Ordinary negative Hölder connection envelope.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:ymgf-div-B-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:ymgf-div-B-estimate@L6168-L6168
DISPOSITION: NODE eq:ymgf-div-B-estimate
REASON: Ordinary divergence connection envelope.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:ymgf-der-div-B-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:ymgf-der-div-B-estimate@L6169-L6170
DISPOSITION: NODE eq:ymgf-der-div-B-estimate
REASON: Ordinary gradient of divergence connection envelope.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:ymgf-approximate-coulomb-gauge#recover-connection
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:ymgf-approximate-coulomb-gauge#recover-connection@L6175-L6183
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge#recover-connection
REASON: Recover the connection by backward time integration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:ymgf-approximate-coulomb-gauge#recover-divergence
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:ymgf-approximate-coulomb-gauge#recover-divergence@L6199-L6224
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge#recover-divergence
REASON: Recover ordinary divergence and one ordinary derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:notation:linear-propagation
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:linear-propagation@L6229-L6241
DISPOSITION: NODE notation:linear-propagation
REASON: Scalar and curvature propagation along a Yang–Mills flow.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:notation:linear-propagation#smooth-background
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#notation:linear-propagation#smooth-background@L6242-L6245
DISPOSITION: NODE notation:linear-propagation#smooth-background
REASON: Propagation on a global smooth background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:notation:linear-propagation#rough-initialization
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#notation:linear-propagation#rough-initialization@L6242-L6245
DISPOSITION: NODE notation:linear-propagation#rough-initialization
REASON: Rough-time initial trace and uniqueness for the linear equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:notation:linear-propagation#positive-overlap
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#notation:linear-propagation#positive-overlap@L6242-L6245
DISPOSITION: NODE notation:linear-propagation#positive-overlap
REASON: Compatibility of rough propagation with positive-time restarts.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:defn:covariant_Holder
KIND: definition
SOURCE: Yang-Mills_Global.tex#defn:covariant_Holder@L6247-L6262
DISPOSITION: NODE defn:covariant_Holder
REASON: Scalar and curvature covariant Hölder norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:defn:covariant_Holder#smooth-gauge-invariance
KIND: claim
SOURCE: Yang-Mills_Global.tex#defn:covariant_Holder#smooth-gauge-invariance@L6264-L6270
DISPOSITION: NODE defn:covariant_Holder#smooth-gauge-invariance
REASON: Gauge invariance of the covariant norms under smooth gauges.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:gronwall-F-pert
KIND: definition
SOURCE: Yang-Mills_Global.tex#eq:gronwall-F-pert@L6274-L6278
DISPOSITION: NODE eq:gronwall-F-pert
REASON: Deterministic curvature loss M_T(B,k).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:notation:gronwall-F-pert
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:gronwall-F-pert@L6274-L6279
DISPOSITION: NODE notation:gronwall-F-pert
REASON: Notation and shared coefficient for M_T.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:pr:admissible_timescale_general
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:admissible_timescale_general@L6286-L6312
DISPOSITION: NODE pr:admissible_timescale_general
REASON: Rough forward Yang–Mills flow modulo an initial gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:admissible_timescale_smallness
KIND: display
SOURCE: Yang-Mills_Global.tex#e:admissible_timescale_smallness@L6286-L6293
DISPOSITION: NODE e:admissible_timescale_smallness
REASON: Product threshold for the rough connection construction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:Aroughpart_0_smallness_general
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Aroughpart_0_smallness_general@L6291-L6292
DISPOSITION: NODE e:Aroughpart_0_smallness_general
REASON: Order-two curvature norm requirement on rough connection data.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:admissible_timescale_Brem_estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#e:admissible_timescale_Brem_estimate@L6294-L6297
DISPOSITION: NODE e:admissible_timescale_Brem_estimate
REASON: Order-two bound on the nonlinear rough remainder.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:Fnorm_bound_roughB_general
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Fnorm_bound_roughB_general@L6302-L6303
DISPOSITION: NODE e:Fnorm_bound_roughB_general
REASON: Rough-flow curvature comparison in L∞.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:Fnorm_bound_roughB_general_L2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Fnorm_bound_roughB_general_L2@L6304-L6305
DISPOSITION: NODE e:Fnorm_bound_roughB_general_L2
REASON: Rough-flow curvature comparison in L2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:prop_perturbed_curvature_average_general
KIND: display
SOURCE: Yang-Mills_Global.tex#e:prop_perturbed_curvature_average_general@L6307-L6311
DISPOSITION: NODE e:prop_perturbed_curvature_average_general
REASON: Signed squared L² expansion for the rough flow.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:ymgf-low-regularity-uniqueness
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:ymgf-low-regularity-uniqueness@L6325-L6331
DISPOSITION: NODE lemma:ymgf-low-regularity-uniqueness
REASON: Uniqueness for rough initial-class Yang–Mills flows.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:B-YMHFsmooth-heat-comparison
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:B-YMHFsmooth-heat-comparison@L6343-L6365
DISPOSITION: NODE le:B-YMHFsmooth-heat-comparison
REASON: Scalar and curvature heat comparison after gauge pairing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:perturbed_YMHF-general
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:perturbed_YMHF-general@L6369-L6395
DISPOSITION: NODE le:perturbed_YMHF-general
REASON: Rough DeTurck solution and normalized recovery gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:perturbed_YMHF_general
KIND: display
SOURCE: Yang-Mills_Global.tex#e:perturbed_YMHF_general@L6375-L6377
DISPOSITION: NODE e:perturbed_YMHF_general
REASON: Order-two weighted nonlinear remainder for the DeTurck solution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:perturbed-YMHF-g-eqution
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:perturbed-YMHF-g-eqution@L6385-L6394
DISPOSITION: NODE eq:perturbed-YMHF-g-eqution
REASON: Terminal-value recovery gauge equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:perturbed_YMHF-general#solve-and-continue
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:perturbed_YMHF-general#solve-and-continue@L6397-L6409
DISPOSITION: NODE le:perturbed_YMHF-general#solve-and-continue
REASON: Close the weighted DeTurck bootstrap and pass to rough data.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:perturbed_YMHF-general#recover-gauge
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:perturbed_YMHF-general#recover-gauge@L6456-L6477
DISPOSITION: NODE le:perturbed_YMHF-general#recover-gauge
REASON: Recover the temporal gauge in the little Hölder space.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:pertrubted_YMHF_curvature
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:pertrubted_YMHF_curvature@L6515-L6529
DISPOSITION: NODE le:pertrubted_YMHF_curvature
REASON: Curvature comparison and signed squared-curvature expansion in DeTurck gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:perturbed_curvature_general
KIND: display
SOURCE: Yang-Mills_Global.tex#e:perturbed_curvature_general@L6516-L6520
DISPOSITION: NODE e:perturbed_curvature_general
REASON: Pointwise rough-reference curvature comparison before gauge transfer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:pertrubted_YMHF_curvature#pointwise-expansion
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:pertrubted_YMHF_curvature#pointwise-expansion@L6531-L6545
DISPOSITION: NODE le:pertrubted_YMHF_curvature#pointwise-expansion
REASON: Expand the perturbed curvature and first derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:pertrubted_YMHF_curvature#signed-expansion
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:pertrubted_YMHF_curvature#signed-expansion@L6547-L6553
DISPOSITION: NODE le:pertrubted_YMHF_curvature#signed-expansion
REASON: Control the errors in the signed curvature expansion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:external:Rad92#smooth-uniqueness
KIND: external
SOURCE: Yang-Mills_Global.tex#external:Rad92#smooth-uniqueness@L6601-L6601
DISPOSITION: NODE external:Rad92#smooth-uniqueness
REASON: Smooth Yang–Mills uniqueness on compact intervals.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:ymgf-low-regularity-uniqueness#initial-gauge
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:ymgf-low-regularity-uniqueness#initial-gauge@L6601-L6607
DISPOSITION: NODE lemma:ymgf-low-regularity-uniqueness#initial-gauge
REASON: Gauge fix a rough temporal flow with initial identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:ymgf-low-regularity-uniqueness#recover-unique-flow
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:ymgf-low-regularity-uniqueness#recover-unique-flow@L6613-L6617
DISPOSITION: NODE lemma:ymgf-low-regularity-uniqueness#recover-unique-flow
REASON: Use parabolic uniqueness and recover the initial gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:invnorm-well-def
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:invnorm-well-def@L6622-L6624
DISPOSITION: NODE lemma:invnorm-well-def
REASON: Existence and comparison of invariant-norm witnesses.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:invnorm-well-def#construct-witness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:invnorm-well-def#construct-witness@L6622-L6626
DISPOSITION: NODE lemma:invnorm-well-def#construct-witness
REASON: Construct an initial-class gauge representative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:invnorm-well-def#compare-witnesses
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:invnorm-well-def#compare-witnesses@L6628-L6640
DISPOSITION: NODE lemma:invnorm-well-def#compare-witnesses
REASON: Compare two initial-class gauges through a smooth stationary gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:B-YMHFsmooth-heat-comparison#absorb-and-differentiate
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:B-YMHFsmooth-heat-comparison#absorb-and-differentiate@L6646-L6657
DISPOSITION: NODE le:B-YMHFsmooth-heat-comparison#absorb-and-differentiate
REASON: Compare gauge-aligned propagations with scalar gradient control.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:sec:higgsdet_estimates#system
KIND: definition
SOURCE: Yang-Mills_Global.tex#sec:higgsdet_estimates#system@L6704-L6721
DISPOSITION: NODE sec:higgsdet_estimates#system
REASON: Deterministic Yang–Mills–Higgs perturbation and linear rough Higgs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Sdet-equation
KIND: definition
SOURCE: Yang-Mills_Global.tex#eq:Sdet-equation@L6707-L6709
DISPOSITION: NODE eq:Sdet-equation
REASON: Deterministic covariant connection equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:higgsdet-equation
KIND: definition
SOURCE: Yang-Mills_Global.tex#eq:higgsdet-equation@L6709-L6712
DISPOSITION: NODE eq:higgsdet-equation
REASON: Deterministic damped Higgs equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:rlinhiggsdet-equation
KIND: definition
SOURCE: Yang-Mills_Global.tex#eq:rlinhiggsdet-equation@L6714-L6715
DISPOSITION: NODE eq:rlinhiggsdet-equation
REASON: Scalar propagation of the rough Higgs datum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:reghiggsdet-equation
KIND: definition
SOURCE: Yang-Mills_Global.tex#eq:reghiggsdet-equation@L6714-L6717
DISPOSITION: NODE eq:reghiggsdet-equation
REASON: Split-off regular Higgs equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:prop:Sdet-higgsdet-estimates
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prop:Sdet-higgsdet-estimates@L6726-L6739
DISPOSITION: NODE prop:Sdet-higgsdet-estimates
REASON: Existence and derivative bounds for the deterministic Higgs system.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Sdet-higgsdet-main-prop-smallness-assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Sdet-higgsdet-main-prop-smallness-assumption@L6727-L6730
DISPOSITION: NODE eq:Sdet-higgsdet-main-prop-smallness-assumption
REASON: Product threshold for the deterministic Higgs system.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Sdet-L-infty-estimates
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Sdet-L-infty-estimates@L6733-L6733
DISPOSITION: NODE eq:Sdet-L-infty-estimates
REASON: Deterministic connection estimate through two derivatives.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:higgsdet-L-infty-estimates
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:higgsdet-L-infty-estimates@L6734-L6734
DISPOSITION: NODE eq:higgsdet-L-infty-estimates
REASON: Deterministic Higgs estimate through two derivatives.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Sdet-L2-estimates
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Sdet-L2-estimates@L6735-L6736
DISPOSITION: NODE eq:Sdet-L2-estimates
REASON: Current-driven L² bound through order one.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:sec:higgsdet_estimates#smooth-remainder-split
KIND: definition
SOURCE: Yang-Mills_Global.tex#sec:higgsdet_estimates#smooth-remainder-split@L6745-L6759
DISPOSITION: NODE sec:higgsdet_estimates#smooth-remainder-split
REASON: Damped large Higgs part, remainder, and smooth linear comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:shiggsdet_eq
KIND: definition
SOURCE: Yang-Mills_Global.tex#e:shiggsdet_eq@L6747-L6749
DISPOSITION: NODE e:shiggsdet_eq
REASON: Damped large-component equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:remhiggsdet_eq
KIND: definition
SOURCE: Yang-Mills_Global.tex#e:remhiggsdet_eq@L6750-L6752
DISPOSITION: NODE e:remhiggsdet_eq
REASON: Zero-trace Higgs remainder equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:shiggsdet-parabolic-bochner
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:shiggsdet-parabolic-bochner@L6754-L6759
DISPOSITION: NODE eq:shiggsdet-parabolic-bochner
REASON: Damped Bochner identity for the large Higgs component.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:pr:shiggsdet_decrease
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:shiggsdet_decrease@L6763-L6775
DISPOSITION: NODE pr:shiggsdet_decrease
REASON: Quantitative norm decrease of the large Higgs component.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:shiggsdet_decrease
KIND: display
SOURCE: Yang-Mills_Global.tex#e:shiggsdet_decrease@L6766-L6769
DISPOSITION: NODE e:shiggsdet_decrease
REASON: Time-linear lower bound on the large Higgs norm drop.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:shiggedet_decrease_L4
KIND: display
SOURCE: Yang-Mills_Global.tex#e:shiggedet_decrease_L4@L6770-L6774
DISPOSITION: NODE e:shiggedet_decrease_L4
REASON: Retained covariant gradient dissipation in the L⁴ norm drop.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:remhiggsdet_bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:remhiggsdet_bound@L6780-L6794
DISPOSITION: NODE le:remhiggsdet_bound
REASON: Small deterministic Higgs remainder and first derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet@L6798-L6812
DISPOSITION: NODE lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet
REASON: Replace the current in both forcing norms by its large Higgs part.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:slinhiggsdet-eq
KIND: definition
SOURCE: Yang-Mills_Global.tex#eq:slinhiggsdet-eq@L6814-L6817
DISPOSITION: NODE eq:slinhiggsdet-eq
REASON: Smooth scalar reference propagation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:shiggsdet-linear-approximation
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:shiggsdet-linear-approximation@L6819-L6824
DISPOSITION: NODE lemma:shiggsdet-linear-approximation
REASON: L⁴ approximation of the large Higgs component by its scalar evolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:def:sdet-higgsdet-continuity-norm
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:sdet-higgsdet-continuity-norm@L6828-L6835
DISPOSITION: NODE def:sdet-higgsdet-continuity-norm
REASON: Weighted deterministic perturbation continuity norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:sec:higgsdet_estimates#linear-rough-bound
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#sec:higgsdet_estimates#linear-rough-bound@L6837-L6844
DISPOSITION: NODE sec:higgsdet_estimates#linear-rough-bound
REASON: Bound the weighted order-two linear rough Higgs norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:Sdet-perturbative-estimates
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:Sdet-perturbative-estimates@L6849-L6854
DISPOSITION: NODE lemma:Sdet-perturbative-estimates
REASON: Weighted perturbative a priori S estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:reghiggsdet-perturbative-estimates
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:reghiggsdet-perturbative-estimates@L6877-L6882
DISPOSITION: NODE lemma:reghiggsdet-perturbative-estimates
REASON: Weighted perturbative bound for the regular Higgs part.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:prop:Sdet-higgsdet-estimates#close-bootstrap
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:Sdet-higgsdet-estimates#close-bootstrap@L6920-L6937
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#close-bootstrap
REASON: Close the coupled deterministic Higgs bootstrap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:prop:Sdet-higgsdet-estimates#control-L2
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:Sdet-higgsdet-estimates#control-L2@L6967-L6986
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#control-L2
REASON: Upgrade the deterministic S estimate to the current-driven weighted L² bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:shiggsdet-L-infty
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:shiggsdet-L-infty@L7032-L7042
DISPOSITION: NODE lemma:shiggsdet-L-infty
REASON: Contraction, smoothing and gradient dissipation for the large Higgs part.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:higgsdet-non-covariant-space-soft
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:higgsdet-non-covariant-space-soft@L7162-L7168
DISPOSITION: NODE lemma:higgsdet-non-covariant-space-soft
REASON: Deterministic Higgs trace in ordinary little negative Hölder space.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:B_Sdet_heat_comparison
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:B_Sdet_heat_comparison@L7180-L7208
DISPOSITION: NODE le:B_Sdet_heat_comparison
REASON: Compare positive restart covariant norms of B+S and B.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:B_Sdet_heat_comparison
KIND: display
SOURCE: Yang-Mills_Global.tex#e:B_Sdet_heat_comparison@L7191-L7196
DISPOSITION: NODE e:B_Sdet_heat_comparison
REASON: Shorter positive restart comparison in the scalar and curvature norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:B_Sdet_heat_comparison_long
KIND: display
SOURCE: Yang-Mills_Global.tex#e:B_Sdet_heat_comparison_long@L7197-L7207
DISPOSITION: NODE e:B_Sdet_heat_comparison_long
REASON: Longer positive restart comparison under the new background loss bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:B_Sdet_heat_comparison#restart
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:B_Sdet_heat_comparison#restart@L7210-L7216
DISPOSITION: NODE le:B_Sdet_heat_comparison#restart
REASON: Discharge the rough-flow restart smallness at positive time.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:pr:iteration_detarministic_bounds
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:iteration_detarministic_bounds@L7235-L7279
DISPOSITION: NODE pr:iteration_detarministic_bounds
REASON: Deterministic energy step with four retained leading terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_detarministic_bounds_connection_assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_detarministic_bounds_connection_assumption@L7237-L7244
DISPOSITION: NODE e:iteration_detarministic_bounds_connection_assumption
REASON: Deterministic energy step connection input bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:phi_0_smallness_global
KIND: display
SOURCE: Yang-Mills_Global.tex#e:phi_0_smallness_global@L7245-L7249
DISPOSITION: NODE e:phi_0_smallness_global
REASON: Three global deterministic Higgs input bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds2@L7257-L7258
DISPOSITION: EXCLUDED
REASON: These summand labels are already part of the retained aggregate deterministic one-step conclusion. Consumers use the aggregate or the named intermediate estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds3@L7259-L7260
DISPOSITION: EXCLUDED
REASON: These summand labels are already part of the retained aggregate deterministic one-step conclusion. Consumers use the aggregate or the named intermediate estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds4
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds4@L7261-L7262
DISPOSITION: EXCLUDED
REASON: These summand labels are already part of the retained aggregate deterministic one-step conclusion. Consumers use the aggregate or the named intermediate estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds5
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds5@L7263-L7265
DISPOSITION: EXCLUDED
REASON: These summand labels are already part of the retained aggregate deterministic one-step conclusion. Consumers use the aggregate or the named intermediate estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:dec_defn
KIND: definition
SOURCE: Yang-Mills_Global.tex#e:dec_defn@L7267-L7272
DISPOSITION: NODE e:dec_defn
REASON: Deterministic decrease at an output time.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_rmk
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_rmk@L7273-L7278
DISPOSITION: NODE e:iteration_deterministic_bounds_rmk
REASON: Crude deterministic energy bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:Dec_lower_bound
KIND: claim
SOURCE: Yang-Mills_Global.tex#e:Dec_lower_bound@L7280-L7287
DISPOSITION: NODE e:Dec_lower_bound
REASON: Nonnegative decrease bounded by the reference energy drop.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:pr:iteration_detarministic_bounds#decrease-initial-energy
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:iteration_detarministic_bounds#decrease-initial-energy@L7280-L7287
DISPOSITION: NODE pr:iteration_detarministic_bounds#decrease-initial-energy
REASON: Bound each deterministic decrease by the common initial energy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:pr:iteration_detarministic_bounds#background-and-smallness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:iteration_detarministic_bounds#background-and-smallness@L7289-L7310
DISPOSITION: NODE pr:iteration_detarministic_bounds#background-and-smallness
REASON: Derive background budgets, smallness and deterministic envelopes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:Fpert_B_bounds
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Fpert_B_bounds@L7290-L7294
DISPOSITION: NODE e:Fpert_B_bounds
REASON: Gronwall and order-two curvature budgets for the perturbed background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:F_bounds
KIND: display
SOURCE: Yang-Mills_Global.tex#e:F_bounds@L7295-L7299
DISPOSITION: NODE e:F_bounds
REASON: Pointwise bound for both background curvatures.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Sdet-size-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Sdet-size-estimate@L7300-L7303
DISPOSITION: NODE eq:Sdet-size-estimate
REASON: Smallness budget at each shorter horizon for the deterministic Higgs system.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:pr:iteration_detarministic_bounds#assemble-energy
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:iteration_detarministic_bounds#assemble-energy@L7312-L7313
DISPOSITION: NODE pr:iteration_detarministic_bounds#assemble-energy
REASON: Assemble the curvature and Higgs power expansions with half the decrease.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid1_intermed_Sdet_L2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid1_intermed_Sdet_L2@L7326-L7327
DISPOSITION: NODE e:iteration_deterministic_bounds_mid1_intermed_Sdet_L2
REASON: Pointwise weighted L² estimate for S and its first derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid1_intermed_Sdet_Linfty
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid1_intermed_Sdet_Linfty@L7328-L7328
DISPOSITION: NODE e:iteration_deterministic_bounds_mid1_intermed_Sdet_Linfty
REASON: Pointwise weighted L∞ estimate for up to two S derivatives.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid1_intermed_rough_part
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid1_intermed_rough_part@L7330-L7333
DISPOSITION: NODE e:iteration_deterministic_bounds_mid1_intermed_rough_part
REASON: Pointwise weighted rough connection envelope.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:F_BS_expansion
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:F_BS_expansion@L7336-L7347
DISPOSITION: NODE le:F_BS_expansion
REASON: Signed curvature expansion after adding the deterministic connection.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:F_BS_expansion
KIND: display
SOURCE: Yang-Mills_Global.tex#e:F_BS_expansion@L7353-L7357
DISPOSITION: NODE e:F_BS_expansion
REASON: Algebraic square-curvature expansion about B.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:F_BS_expansion#gauge-aligned-curvature-cross
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:F_BS_expansion#gauge-aligned-curvature-cross@L7366-L7377
DISPOSITION: NODE le:F_BS_expansion#gauge-aligned-curvature-cross
REASON: Integrate the smooth curvature–curl S pairing in the aligned gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:iteration_deterministic_bounds_mid2
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:iteration_deterministic_bounds_mid2@L7413-L7428
DISPOSITION: NODE le:iteration_deterministic_bounds_mid2
REASON: Retain three quarters of the L⁴ norm drop and the rough linear pairing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:phi_different_parts_bounds
KIND: display
SOURCE: Yang-Mills_Global.tex#e:phi_different_parts_bounds@L7416-L7420
DISPOSITION: NODE e:phi_different_parts_bounds
REASON: Linear rough and Higgs remainder envelopes for the Lᵖ expansions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:iteration_deterministic_bounds_mid3
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:iteration_deterministic_bounds_mid3@L7481-L7488
DISPOSITION: NODE le:iteration_deterministic_bounds_mid3
REASON: Retain three quarters of the Lʳ norm drop.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:iteration_deterministic_bounds_mid4
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:iteration_deterministic_bounds_mid4@L7512-L7527
DISPOSITION: NODE le:iteration_deterministic_bounds_mid4
REASON: Absorb the current energy error into an arbitrary fraction of the L⁴ drop.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:iteration_deterministic_bounds_mid5
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:iteration_deterministic_bounds_mid5@L7566-L7577
DISPOSITION: NODE le:iteration_deterministic_bounds_mid5
REASON: Transfer the retained L⁴ pairing to the smooth background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:D_BS_F_BS
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:D_BS_F_BS@L7611-L7619
DISPOSITION: NODE le:D_BS_F_BS
REASON: Weighted pointwise derivative of the final deterministic curvature.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:section:deterministic-rough
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:deterministic-rough@L6147-L6154
DISPOSITION: EXCLUDED
REASON: Opens §5 and previews rough flow, deterministic Higgs and energy. No proposition is stated here.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:sec:rough_YMHF
KIND: heading
SOURCE: Yang-Mills_Global.tex#sec:rough_YMHF@L6281-L6285
DISPOSITION: EXCLUDED
REASON: Section delimiter and explanation of the smooth/rough split; the mathematical split is recorded in pr:admissible_timescale_general.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:sec:higgsdet_estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#sec:higgsdet_estimates@L6700-L6705
DISPOSITION: EXCLUDED
REASON: Section delimiter; the shared positive-time background assumptions are recorded in sec:higgsdet_estimates#system at L6704.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:section:global-iteration-monotone-quantities-deterministic
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:global-iteration-monotone-quantities-deterministic@L7230-L7234
DISPOSITION: EXCLUDED
REASON: Section delimiter and motivation for the energy step; the result begins L7235.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:B-from-covd-FB
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:B-from-covd-FB@L6176-L6178
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge#recover-connection
REASON: Exact backward integral for B; integrated in the pointwise bound and differentiated at L6216.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:ymgf-lower-regularity-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:ymgf-lower-regularity-intermediate@L6182-L6184
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge#recover-connection
REASON: Uniform pairing bound for the normalized test and all scales; yields the stated negative Hölder norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:div-B-evolution
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:div-B-evolution@L6200-L6202
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge#recover-divergence
REASON: Exact divergence evolution, reused in the first divergence estimate and differentiated at L6205.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:der-div-evolution
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:der-div-evolution@L6206-L6211
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge#recover-divergence
REASON: Three differentiated terms, each integrated using the new curvature and connection derivative estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:ymgf-intermediate-M2-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:ymgf-intermediate-M2-estimate@L6213-L6215
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge#recover-divergence
REASON: Second covariant curvature derivative obtained by the heat kernel on the positive slab and reused to bound ∂B.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:B-sharp
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:B-sharp@L6371-L6373
DISPOSITION: NODE le:perturbed_YMHF-general
REASON: Exact infinitesimal DeTurck flow equation, including the perturbed outer derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:gauge-transformation-regularity
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:gauge-transformation-regularity@L6386-L6388
DISPOSITION: NODE le:perturbed_YMHF-general#recover-gauge
REASON: Endpoint little Hölder time continuity and positive-time smoothness of the terminal-value gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:B-minus-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:B-minus-equation@L6398-L6400
DISPOSITION: NODE le:perturbed_YMHF-general#solve-and-continue
REASON: Linear reference operator and the quadratic and cubic perturbative force, with rough trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Brem-continuity-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Brem-continuity-estimate@L6432-L6432
DISPOSITION: NODE le:perturbed_YMHF-general#solve-and-continue
REASON: Weighted nonlinear remainder bound with quadratic and cubic powers of the continuity norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:YMHFrough-continuity-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:YMHFrough-continuity-estimate@L6433-L6433
DISPOSITION: NODE le:perturbed_YMHF-general#solve-and-continue
REASON: Adds K from linear propagation and closes the weighted bootstrap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:YMHF-perturbed-ptl-t-g
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:YMHF-perturbed-ptl-t-g@L6460-L6462
DISPOSITION: NODE le:perturbed_YMHF-general#recover-gauge
REASON: Weighted time logarithmic derivative controls the uniform trace and Hölder comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:perturbed-YMHF-dg-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:perturbed-YMHF-dg-bound@L6468-L6470
DISPOSITION: NODE le:perturbed_YMHF-general#recover-gauge
REASON: Weighted spatial gauge derivative, for the parabolic-scale spatial comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:DeTurck-YM-lwp-h-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:DeTurck-YM-lwp-h-intermediate@L6480-L6482
DISPOSITION: NODE le:perturbed_YMHF-general#recover-gauge
REASON: Flat space-time curvature of the pure gauge gives the differentiated recovery equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Brem-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Brem-estimate@L6533-L6533
DISPOSITION: NODE le:pertrubted_YMHF_curvature#pointwise-expansion
REASON: Zeroth-order remainder, reused in the squared curvature errors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:curl-Brem-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:curl-Brem-estimate@L6534-L6534
DISPOSITION: NODE le:pertrubted_YMHF_curvature#pointwise-expansion
REASON: First covariant derivative of the remainder, reused in the squared curvature errors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:covd-FB-time-weighted-estimate-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:covd-FB-time-weighted-estimate-intermediate@L6561-L6563
DISPOSITION: NODE le:pertrubted_YMHF_curvature#signed-expansion
REASON: Time-weighted derivative bound used immediately after integration by parts in the delicate signed expansion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:B-YMHFsmooth-heat-comparison_intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#e:B-YMHFsmooth-heat-comparison_intermediate@L6674-L6677
DISPOSITION: NODE le:B-YMHFsmooth-heat-comparison#absorb-and-differentiate
REASON: Gauge isometry plus the absorbed scalar difference controls the undifferenced solution and feeds the gradient estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:remark:soft-smoothness-assumption
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#remark:soft-smoothness-assumption@L6741-L6743
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#close-bootstrap
REASON: Smooth-data approximation and rough limiting bridge omitted by the paper; the proof invokes it at L6921.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:bil-covd-higgsdet-higgsdet-replace-shiggsdet-remhiggsdet-assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:bil-covd-higgsdet-higgsdet-replace-shiggsdet-remhiggsdet-assumption@L6800-L6802
DISPOSITION: NODE lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet
REASON: The required K bounds the two weighted remainder norms in the bilinear force comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:N-t-def
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:N-t-def@L6830-L6833
DISPOSITION: NODE def:sdet-higgsdet-continuity-norm
REASON: Both exact order-two time-weighted sup norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:rlinhiggsdet-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:rlinhiggsdet-estimate@L6838-L6840
DISPOSITION: NODE sec:higgsdet_estimates#linear-rough-bound
REASON: Third, second-derivative bound from the positive-half-slab scalar kernel; orders zero and one come from the norm definition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:N-t-higgsdet-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:N-t-higgsdet-estimate@L6842-L6844
DISPOSITION: NODE sec:higgsdet_estimates#linear-rough-bound
REASON: Adds the regular and linear rough terms for the coupled bootstrap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:reghiggsdet-perturbative-estimates-intermediate-equation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:reghiggsdet-perturbative-estimates-intermediate-equation@L6891-L6894
DISPOSITION: NODE lemma:reghiggsdet-perturbative-estimates
REASON: Flat-reference covariant Laplacian expansion in the regular Higgs equation around B.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:reghiggsdet-perturbative-estimate-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:reghiggsdet-perturbative-estimate-intermediate@L6903-L6905
DISPOSITION: NODE lemma:reghiggsdet-perturbative-estimates
REASON: Intermediate order-two Duhamel bound on the nonlinear zero-trace part.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Nt-Sdet-a-priori
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Nt-Sdet-a-priori@L6925-L6925
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#close-bootstrap
REASON: Uses the conditional connection inequality in the coupled bootstrap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Nt-shiggsdet-a-priori
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Nt-shiggsdet-a-priori@L6926-L6928
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#close-bootstrap
REASON: Uses the regular Higgs inequality with the linear rough bound inserted.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:small-constant-c1-choice-continuity
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:small-constant-c1-choice-continuity@L6931-L6933
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#close-bootstrap
REASON: Fixes c₁ relative to the absolute continuity constants and barriers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:continuity-Sdet-condition
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:continuity-Sdet-condition@L6936-L6936
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#close-bootstrap
REASON: Connection continuity barrier before improving it.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:continuity-shiggsdet-condition
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:continuity-shiggsdet-condition@L6937-L6937
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#close-bootstrap
REASON: Regular Higgs continuity barrier before improving it.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:continuity-Sdet-smallness
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:continuity-Sdet-smallness@L6941-L6942
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#close-bootstrap
REASON: Localized weighted connection smallness, reused in both energy absorptions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:continuity-shiggsdet-smallness
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:continuity-shiggsdet-smallness@L6943-L6943
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#close-bootstrap
REASON: Localized regular Higgs smallness needed to improve the coupled barriers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Sdet-L2-estimate-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Sdet-L2-estimate-intermediate@L6968-L6973
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#control-L2
REASON: Energy bound before absorbing the interactions from S.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:Sdet-L2-estimate-regularity-zero-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:Sdet-L2-estimate-regularity-zero-intermediate@L6976-L6978
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#control-L2
REASON: The absorbed zeroth-order estimate also bounds the lower term in the differentiated energy estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:shiggsdet-decrease-intermediate-assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:shiggsdet-decrease-intermediate-assumption@L7010-L7012
DISPOSITION: NODE e:shiggsdet_decrease
REASON: Half-norm terminal dichotomy determining which integrated power estimate is used.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:remhiggsdet-Sdet-estimate-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:remhiggsdet-Sdet-estimate-intermediate@L7049-L7051
DISPOSITION: NODE le:remhiggsdet_bound
REASON: Time-weighted connection smallness used to absorb the Higgs remainder force.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:remhiggsdet-perturbative-estimate-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:remhiggsdet-perturbative-estimate-intermediate@L7060-L7063
DISPOSITION: NODE le:remhiggsdet_bound
REASON: The scalar order-zero and order-one Duhamel estimate with both forcing time norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:remhiggsdet-upper-bd-notation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:remhiggsdet-upper-bd-notation@L7086-L7088
DISPOSITION: NODE le:remhiggsdet_bound
REASON: Defines A collecting all three mixed powers of the large linear-scale and rough Higgs profiles.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:remhiggsdet-intermediate-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:remhiggsdet-intermediate-estimate@L7100-L7105
DISPOSITION: NODE le:remhiggsdet_bound
REASON: Combined continuity inequality before absorption and the estimate of A.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:eq:higgsdet-non-covariant-space-soft
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:higgsdet-non-covariant-space-soft@L7164-L7166
DISPOSITION: NODE lemma:higgsdet-non-covariant-space-soft
REASON: The two ordinary time-weighted connection coefficients are required in the flat heat forcing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:B_Sdet_heat_comparison_long_assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#e:B_Sdet_heat_comparison_long_assumption@L7197-L7202
DISPOSITION: NODE e:B_Sdet_heat_comparison_long
REASON: Budget on the new smooth reference, including the order-one factor and horizon T′.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:B_Sdet_heat_comparison_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:B_Sdet_heat_comparison_mid@L7218-L7221
DISPOSITION: NODE le:B_Sdet_heat_comparison#restart
REASON: Gauge-aligned comparison for the zeroth-order restart evolution of the same datum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds1@L7254-L7256
DISPOSITION: NODE pr:iteration_detarministic_bounds#assemble-energy
REASON: Initial energy minus half of Dec_t plus the admissible t-power error.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds@L7252-L7266
DISPOSITION: NODE pr:iteration_detarministic_bounds
REASON: Composite minilab binds the full inequality, including the four separately labeled leading terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid1@L7340-L7346
DISPOSITION: NODE le:F_BS_expansion
REASON: Complete signed curvature inequality before absorbing the current term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid1_mid1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid1_mid1@L7369-L7370
DISPOSITION: NODE le:F_BS_expansion#gauge-aligned-curvature-cross
REASON: Smooth curvature pairing after conjugating B and S to the same gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid1_mid2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid1_mid2@L7371-L7374
DISPOSITION: NODE le:F_BS_expansion#gauge-aligned-curvature-cross
REASON: Perturbative curvature pairing in the same aligned gauge.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid2@L7423-L7424
DISPOSITION: NODE le:iteration_deterministic_bounds_mid2
REASON: The initial L⁴ term, three-quarter retained drop and admissible error.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid22
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid22@L7425-L7426
DISPOSITION: NODE le:iteration_deterministic_bounds_mid2
REASON: The retained quartic pairing linear in h⁻_lin, subsequently transferred by mid5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:Dec_2_lower_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:Dec_2_lower_bound@L7444-L7446
DISPOSITION: NODE le:iteration_deterministic_bounds_mid2
REASON: Large norm branch compares the L⁴ drop with t||h₀⁺||₄^(γ₁+2).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:L4_expansion_mid1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:L4_expansion_mid1@L7452-L7454
DISPOSITION: NODE le:iteration_deterministic_bounds_mid2
REASON: Retains the leading term and extracts the difference of the fourth powers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:L4_expansion_mid2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:L4_expansion_mid2@L7455-L7457
DISPOSITION: NODE le:iteration_deterministic_bounds_mid2
REASON: The mixed powers and h_rem terms are controlled after retaining the linear pairing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:young_shiggsdet_decrease_L4
KIND: display
SOURCE: Yang-Mills_Global.tex#e:young_shiggsdet_decrease_L4@L7463-L7466
DISPOSITION: NODE le:iteration_deterministic_bounds_mid2
REASON: Young absorbs the higher Higgs term into the L⁴ decrease with an admissible power error.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:L4_expansion_mid2_Young
KIND: display
SOURCE: Yang-Mills_Global.tex#e:L4_expansion_mid2_Young@L7473-L7476
DISPOSITION: NODE le:iteration_deterministic_bounds_mid2
REASON: Controls the residual mixed terms using the same dissipative Young estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid3@L7485-L7487
DISPOSITION: NODE le:iteration_deterministic_bounds_mid3
REASON: Complete Lʳ inequality with three-quarters of the large-component drop.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid4
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid4@L7523-L7526
DISPOSITION: NODE le:iteration_deterministic_bounds_mid4
REASON: Complete current absorption with an arbitrary fraction ε and error C_εt^(−1+κ).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:shiggedet_decrease_L4_appli
KIND: display
SOURCE: Yang-Mills_Global.tex#e:shiggedet_decrease_L4_appli@L7540-L7542
DISPOSITION: NODE le:iteration_deterministic_bounds_mid4
REASON: Current square bounded by the minimum of the γ₁ power drop divided by the terminal norm power and the initial fourth power.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:iteration_deterministic_bounds_mid5
KIND: display
SOURCE: Yang-Mills_Global.tex#e:iteration_deterministic_bounds_mid5@L7573-L7576
DISPOSITION: NODE le:iteration_deterministic_bounds_mid5
REASON: Transfers the retained quartic pairing to the reference heat background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:D_BS_F_BS
KIND: display
SOURCE: Yang-Mills_Global.tex#e:D_BS_F_BS@L7615-L7617
DISPOSITION: NODE le:D_BS_F_BS
REASON: The explicit three-term derivative bound, with the terminal smooth curvature and square root of the L⁴ drop.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:section:deterministic-rough#curvature-weights
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:deterministic-rough#curvature-weights@L6158-L6162
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge
REASON: Defines both M₀ and M₁, including their time weights and the possibility that estimates have infinite right-hand side.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:ymgf-approximate-coulomb-gauge#scale-test-integration
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:ymgf-approximate-coulomb-gauge#scale-test-integration@L6185-L6197
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge#recover-connection
REASON: Positive cutoff t₀=λ² separates the direct L∞ estimate from derivative integration by parts.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:ymgf-approximate-coulomb-gauge#connection-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:ymgf-approximate-coulomb-gauge#connection-derivative@L6216-L6224
DISPOSITION: NODE lemma:ymgf-approximate-coulomb-gauge#recover-divergence
REASON: Differentiated backward equation and weighted ordinary first derivative used in the final divergence estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:pr:admissible_timescale_general#zero-reference
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:admissible_timescale_general#zero-reference@L6314-L6318
DISPOSITION: NODE pr:admissible_timescale_general, lemma:invnorm-well-def#construct-witness
REASON: Flat reference yields a choice of K on a fixed horizon and shrinking T then guarantees the product threshold.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:perturbed_YMHF-general#weighted-source-norms
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:perturbed_YMHF-general#weighted-source-norms@L6407-L6433
DISPOSITION: NODE le:perturbed_YMHF-general#solve-and-continue
REASON: Remainder equation, N₂(G) time weights, source derivative and power gains from the quadratic and cubic terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:perturbed_YMHF-general#critical-endpoint
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:perturbed_YMHF-general#critical-endpoint@L6493-L6510
DISPOSITION: NODE le:perturbed_YMHF-general#recover-gauge
REASON: The gauge endpoint uses a Cauchy argument in little C^(−κ), a flat heat difference, and two integrable errors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:pertrubted_YMHF_curvature#addition-identity
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:pertrubted_YMHF_curvature#addition-identity@L6536-L6544
DISPOSITION: NODE le:pertrubted_YMHF_curvature#pointwise-expansion
REASON: Exact curvature addition formula and perturbed derivative, directly reused at L14820–14829 in the modified step.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:invnorm-well-def#rough-gauge-bridge
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:invnorm-well-def#rough-gauge-bridge@L6628-L6630
DISPOSITION: NODE lemma:invnorm-well-def#compare-witnesses
REASON: Weighted gauge compatibility with rough initial g₁g₂⁻¹ is invoked without proof and retained as a source gap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:B-YMHFsmooth-heat-comparison#scalar-gauge-difference
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:B-YMHFsmooth-heat-comparison#scalar-gauge-difference@L6646-L6669
DISPOSITION: NODE le:B-YMHFsmooth-heat-comparison#absorb-and-differentiate
REASON: Cancelling gauge ODE, zero-trace difference force and the scalar supremum absorption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:B-YMHFsmooth-heat-comparison#positive-half-slab
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:B-YMHFsmooth-heat-comparison#positive-half-slab@L6678-L6686
DISPOSITION: NODE le:B-YMHFsmooth-heat-comparison#absorb-and-differentiate
REASON: Rough B derivative estimate from smooth positive half-slab and curvature norm transfer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:B-YMHFsmooth-heat-comparison#curvature-difference
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:B-YMHFsmooth-heat-comparison#curvature-difference@L6688-L6697
DISPOSITION: NODE le:B-YMHFsmooth-heat-comparison#absorb-and-differentiate
REASON: Curvature-potential difference and separate Gronwall-weighted absorption, whose last details are omitted.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:prop:Sdet-higgsdet-estimates#weighted-differentiated-L2
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prop:Sdet-higgsdet-estimates#weighted-differentiated-L2@L6979-L6991
DISPOSITION: NODE prop:Sdet-higgsdet-estimates#control-L2
REASON: Apply the precise abstract weighted identity and use zeroth-order control of the curvature force.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet#weighted-current
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet#weighted-current@L7123-L7134
DISPOSITION: NODE lemma:bil-covd-higgsdet-higgsdet-replace-shiggsdet
REASON: First current norm is expanded explicitly; the weighted counterpart is invoked and remains an obligation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:B_Sdet_heat_comparison#restart-smallness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:B_Sdet_heat_comparison#restart-smallness@L7210-L7216
DISPOSITION: NODE le:B_Sdet_heat_comparison#restart
REASON: Order-two curvature norm of S(t) and the smallness product for the smooth positive restart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:e:Dec_lower_bound#rare-difference-use
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#e:Dec_lower_bound#rare-difference-use@L7280-L7287
DISPOSITION: NODE pr:iteration_detarministic_bounds#decrease-initial-energy
REASON: Both decreases at fixed input are bounded by the same initial energy. L14965–14974 then uses identical-time cancellation and the rare event estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:pr:iteration_detarministic_bounds#Higgs-remainder-envelopes
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:iteration_detarministic_bounds#Higgs-remainder-envelopes@L7307-L7310
DISPOSITION: NODE pr:iteration_detarministic_bounds#background-and-smallness
REASON: The linear rough and remainder bounds, with a weighted derivative of h_rem, are needed by mid2–mid4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:pr:iteration_detarministic_bounds#crude-powers
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:iteration_detarministic_bounds#crude-powers@L7315-L7320
DISPOSITION: NODE e:iteration_deterministic_bounds_rmk
REASON: The four retained terms admit the displayed power bounds at the rough horizon; all satisfy the t^(−7/4) bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:iteration_deterministic_bounds_mid4#three-cases
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:iteration_deterministic_bounds_mid4#three-cases@L7543-L7562
DISPOSITION: NODE le:iteration_deterministic_bounds_mid4
REASON: Small initial mass, large drop and a comparable terminal mass give the three current absorption regimes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:le:D_BS_F_BS#curvature-product
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:D_BS_F_BS#curvature-product@L7623-L7643
DISPOSITION: NODE le:D_BS_F_BS
REASON: Adds the derivatives of the curvature difference and the perturbation in the outer derivative. The latter uses the current absorption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:lemma:ymgf-low-regularity-uniqueness#div-curl-question
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:ymgf-low-regularity-uniqueness#div-curl-question@L6334-L6339
DISPOSITION: EXCLUDED
REASON: The divergence–curl discussion is an explicitly open alternative with different hypotheses, and no downstream proof invokes it.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:section:deterministic-rough#inactive-source
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:deterministic-rough#inactive-source@L6157-L7380
DISPOSITION: EXCLUDED
REASON: Commented-out TeX includes alternate or obsolete figures and labels, including L6299–6301 and L6378–6384. These lines do not constitute source claims.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:section:deterministic-rough#transitions
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:deterministic-rough#transitions@L6227-L7647
DISPOSITION: EXCLUDED
REASON: Unlabeled section transitions, proof/environment delimiters and whitespace have no mathematical output. This envelope does not exclude any separately recorded substantive text. Exact transition clusters are listed in the accepted incoming packet.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex/root/heat_parametrix
REVIEWER: claude-opus:0bc727c9-13c9-4749-b895-0f2428e25a41

ITEM: inv:main:eq-covariant-local-condition-1
KIND: display
SOURCE: Yang-Mills_Global.tex#main:eq-covariant-local-condition-1@L1795-L1801
DISPOSITION: NODE main:eq-covariant-local-condition-1
REASON: Local theorem curvature condition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:eq-covariant-local-condition-2
KIND: display
SOURCE: Yang-Mills_Global.tex#main:eq-covariant-local-condition-2@L1795-L1801
DISPOSITION: NODE main:eq-covariant-local-condition-2
REASON: Local theorem Higgs initial condition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:thm-covariant-local
KIND: theorem
SOURCE: Yang-Mills_Global.tex#main:thm-covariant-local@L1795-L1814
DISPOSITION: NODE main:thm-covariant-local
REASON: Covariant local well-posedness.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:thm-covariant-local#reconstruct
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-covariant-local@L1807-L1813
DISPOSITION: NODE main:thm-covariant-local#reconstruct
REASON: Reconstruction and ordinary convergence on the good event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:thm-covariant-local#regularized-solutions
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-covariant-local@L1807-L1813
DISPOSITION: NODE main:thm-covariant-local#regularized-solutions
REASON: Regularized solution identification and continuation on the good interval.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:section:covariant-Ansatz
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:covariant-Ansatz@L7648-L7648
DISPOSITION: EXCLUDED
REASON: Section heading; the initial setup is carried by local:eq-SYM and local:eq-B.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-SYM
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-SYM@L7650-L7658
DISPOSITION: EXCLUDED
REASON: The rigorous regularized equation and convergence proof use main:eq-SYMH-eps and the enhanced-data event. This record is the motivating decomposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-B
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-B@L7658-L7662
DISPOSITION: NODE local:eq-B
REASON: Deterministic Yang–Mills background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-SYM#noncovariant-precedents
KIND: citation
SOURCE: Yang-Mills_Global.tex#local:eq-SYM@L7663-L7665
DISPOSITION: EXCLUDED
REASON: CCHS22 and BC23 are comparisons; the source follows the covariant decomposition in the subsequent formulas.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:section:covariant-Ansatz#smooth-approximation
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:covariant-Ansatz@L7668-L7668
DISPOSITION: EXCLUDED
REASON: Subsection heading without a separate mathematical assertion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-SYM#smooth-mollifier-background
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-SYM@L7670-L7670
DISPOSITION: EXCLUDED
REASON: The cited noncovariant smooth approximations explain the choice of covariant smoothing; the operative formula is local:eq-xi-zeta-smooth-approximation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-xi-zeta-smooth-approximation
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-xi-zeta-smooth-approximation@L7670-L7677
DISPOSITION: NODE local:eq-xi-zeta-smooth-approximation
REASON: Covariant smooth approximations to the two noises.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-xi-zeta-smooth-approximation#distributional-limit
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-xi-zeta-smooth-approximation@L7679-L7680
DISPOSITION: EXCLUDED
REASON: The rigorous regularized equation and convergence proof use main:eq-SYMH-eps and the enhanced-data event. This record is the motivating decomposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-xi-zeta-smooth-approximation#gauge-law
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-xi-zeta-smooth-approximation@L7680-L7684
DISPOSITION: EXCLUDED
REASON: Introductory gauge-in-law explanation. The root construction uses its own regularized forcing formula and the conditional noise law at the actual restart.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-xi-zeta-smooth-approximation#kernel-covariance
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-xi-zeta-smooth-approximation@L7680-L7682
DISPOSITION: EXCLUDED
REASON: Introductory description of kernel transformation. The root arguments use their individual gauge transport and comparison claims.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-xi-zeta-smooth-approximation#white-noise-law
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-xi-zeta-smooth-approximation@L7681-L7684
DISPOSITION: EXCLUDED
REASON: Introductory noise law. The stopped conditional noise arguments use the exact yet separately recorded past, fresh noise and gauge measurability conditions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-renormalization-operators
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-renormalization-operators@L7685-L7693
DISPOSITION: NODE local:eq-renormalization-operators
REASON: Regularized connection and Higgs renormalization maps.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:eq-renormalization-operators#gauge-in-law-outlook
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-renormalization-operators@L7695-L7695
DISPOSITION: EXCLUDED
REASON: Describes the purpose of the counterterms and cites later gauge-in-law results. The formula is active here and law equivalence has separate proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-SYM-coordinates-eps
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-SYM-coordinates-eps@L7695-L7704
DISPOSITION: NODE local:eq-SYM-coordinates-eps
REASON: Coordinate form of the regularized SYMH system.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-C
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-C@L7705-L7714
DISPOSITION: NODE local:eq-C
REASON: Shifted evolution with retained curvature potential.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:notation-omit-B
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:notation-omit-B@L7716-L7726
DISPOSITION: NODE local:notation-omit-B
REASON: Suppression of the covariant background subscript.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-C-simplified
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-C-simplified@L7727-L7735
DISPOSITION: NODE local:eq-C-simplified
REASON: Component-free shifted evolution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-higgsdet
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet@L7736-L7743
DISPOSITION: NODE local:eq-higgsdet
REASON: Deterministic Higgs equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:eq-Sdet
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Sdet@L7736-L7742
DISPOSITION: NODE local:eq-Sdet
REASON: Deterministic connection component.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:eq-higgsdet#initial-datum
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet@L7741-L7743
DISPOSITION: NODE local:eq-higgsdet#initial-datum
REASON: Initial data for deterministic connection and Higgs components.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-linear-stochastic
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-linear-stochastic@L7743-L7749
DISPOSITION: NODE local:eq-linear-stochastic
REASON: Two inhomogeneous linear stochastic equations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-linear-stochastic-integral-version
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-linear-stochastic-integral-version@L7750-L7758
DISPOSITION: NODE local:eq-linear-stochastic-integral-version
REASON: Kernel form of both linear stochastic fields.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-A-quadratic-stochastic
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-A-quadratic-stochastic@L7760-L7761
DISPOSITION: NODE local:eq-A-quadratic-stochastic
REASON: Connection bracket quadratic.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-phi-quadratic-stochastic
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-phi-quadratic-stochastic@L7762-L7763
DISPOSITION: NODE local:eq-phi-quadratic-stochastic
REASON: Higgs bilinear quadratic in the connection.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-mixed-quadratic-stochastic
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-mixed-quadratic-stochastic@L7764-L7765
DISPOSITION: NODE local:eq-mixed-quadratic-stochastic
REASON: Mixed quadratic in the Higgs carrier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-def
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-Z-def@L7767-L7775
DISPOSITION: NODE local:eq-Z-def
REASON: Nonlinear remainders before paracontrolling.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-def#connection-evolution
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-Z-def@L7776-L7788
DISPOSITION: NODE local:eq-Z-def#connection-evolution
REASON: Expand the connection remainder equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-new-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Z-new-1@L7779-L7780
DISPOSITION: NODE local:eq-Z-new-1
REASON: Bracket interactions linear in L_A and W.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-new-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Z-new-2@L7781-L7781
DISPOSITION: NODE local:eq-Z-new-2
REASON: Connection bracket difference.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-new-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Z-new-3@L7782-L7782
DISPOSITION: NODE local:eq-Z-new-3
REASON: Connection cubic difference.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-new-4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Z-new-4@L7783-L7784
DISPOSITION: NODE local:eq-Z-new-4
REASON: Off-diagonal Higgs bilinear interactions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-new-5
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Z-new-5@L7785-L7785
DISPOSITION: NODE local:eq-Z-new-5
REASON: Higgs derivative difference in the connection.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-new-6
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Z-new-6@L7786-L7786
DISPOSITION: NODE local:eq-Z-new-6
REASON: Higgs action difference in the connection.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-new-7
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Z-new-7@L7787-L7787
DISPOSITION: NODE local:eq-Z-new-7
REASON: Original connection counterterm on the remainder sum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-def#higgs-evolution
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-Z-def@L7789-L7796
DISPOSITION: NODE local:eq-Z-def#higgs-evolution
REASON: Expand the Higgs remainder equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-z-new-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-z-new-1@L7791-L7792
DISPOSITION: NODE local:eq-z-new-1
REASON: Mixed derivative cross interactions in the Higgs equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-z-new-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-z-new-2@L7793-L7793
DISPOSITION: NODE local:eq-z-new-2
REASON: Higgs first-order difference.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-z-new-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-z-new-3@L7794-L7794
DISPOSITION: NODE local:eq-z-new-3
REASON: Higgs connection-action cubic difference.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-z-new-4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-z-new-4@L7795-L7795
DISPOSITION: NODE local:eq-z-new-4
REASON: Scalar cubic difference and original Higgs counterterm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-def#why-paracontrolled
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-Z-def@L7797-L7798
DISPOSITION: EXCLUDED
REASON: Explains why ordinary product regularities do not close the proof. The operative dyadic decomposition is recorded at L7994 onward.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Z-def#deterministic-subtractions-explanation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-Z-def@L7800-L7803
DISPOSITION: EXCLUDED
REASON: Explains the role of the deterministic subtractions. The terms occur in the actual evolution and quantitative remainder records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:section:covariant-Ansatz#paracontrolled-ansatz
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:covariant-Ansatz@L7978-L7978
DISPOSITION: EXCLUDED
REASON: Subsection heading without a separate mathematical assertion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-Ansatz#BC23-precedent
KIND: citation
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-Ansatz@L7980-L7980
DISPOSITION: EXCLUDED
REASON: A methodological citation. The actual source uses its own covariant products and includes the Higgs terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:notation-omitting-subscript
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:notation-omitting-subscript@L7982-L7991
DISPOSITION: EXCLUDED
REASON: The corresponding negative Hölder convergence and nonlinear inequalities supply the source outputs. This further remark is explanatory.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-Ansatz
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-Ansatz@L7994-L8005
DISPOSITION: NODE local:eq-paracontrolled-Ansatz
REASON: Two-component paracontrolled splitting of both remainders.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Xwhite-K
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Xwhite-K@L8007-L8008
DISPOSITION: NODE local:eq-Xwhite-K
REASON: Initial localized Xwhite equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Xblack-K
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Xblack-K@L8009-L8009
DISPOSITION: NODE local:eq-Xblack-K
REASON: Initial localized Xblack equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-phix-K
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-phix-K@L8012-L8015
DISPOSITION: NODE local:eq-phix-K
REASON: Initial localized phix equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-new-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-new-1@L8019-L8019
DISPOSITION: NODE local:eq-Y-new-1
REASON: Initial smooth-remainder forcing Y-new-1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-new-1p
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-new-1p@L8020-L8020
DISPOSITION: NODE local:eq-Y-new-1p
REASON: Initial smooth-remainder forcing Y-new-1p.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-new-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-new-2@L8021-L8024
DISPOSITION: NODE local:eq-Y-new-2
REASON: Initial smooth-remainder forcing Y-new-2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-new-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-new-3@L8025-L8027
DISPOSITION: EXCLUDED
REASON: The proof uses final coordinate terms and their counterterm split. These are intermediate forms before that algebraic rearrangement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-new-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-new-1@L8030-L8033
DISPOSITION: NODE local:eq-y-new-1
REASON: Initial smooth-remainder forcing y-new-1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-new-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-new-2@L8034-L8034
DISPOSITION: EXCLUDED
REASON: The proof uses final coordinate terms and their counterterm split. These are intermediate forms before that algebraic rearrangement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-rewriting-high-high
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-rewriting-high-high@L8038-L8047
DISPOSITION: NODE local:lem-rewriting-high-high
REASON: Total derivative in equivariant block products.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-para-rewriting-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-para-rewriting-1@L8066-L8068
DISPOSITION: NODE local:eq-para-rewriting-1
REASON: Covariant paraproduct rewriting row 1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-para-rewriting-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-para-rewriting-2@L8069-L8071
DISPOSITION: NODE local:eq-para-rewriting-2
REASON: Covariant paraproduct rewriting row 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-para-rewriting-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-para-rewriting-3@L8072-L8073
DISPOSITION: NODE local:eq-para-rewriting-3
REASON: Covariant paraproduct rewriting row 3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Lie-bracket-term
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-Lie-bracket-term@L8075-L8080
DISPOSITION: NODE local:eq-Lie-bracket-term
REASON: Renormalizable bracket form Λ.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-para-rewriting-4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-para-rewriting-4@L8086-L8087
DISPOSITION: NODE local:eq-para-rewriting-4
REASON: Covariant paraproduct rewriting row 4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-para-rewriting-5
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-para-rewriting-5@L8088-L8091
DISPOSITION: NODE local:eq-para-rewriting-5
REASON: Covariant paraproduct rewriting row 5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-para-rewriting-6
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-para-rewriting-6@L8094-L8099
DISPOSITION: NODE local:eq-para-rewriting-6
REASON: Covariant paraproduct rewriting row 6.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-para-rewriting-7
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-para-rewriting-7@L8101-L8106
DISPOSITION: NODE local:eq-para-rewriting-7
REASON: Covariant paraproduct rewriting row 7.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Xwhiteop-K
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-Xwhiteop-K@L8108-L8110
DISPOSITION: NODE local:eq-Xwhiteop-K
REASON: Duhamel operator for Xwhite.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Xblackop-K
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-Xblackop-K@L8111-L8112
DISPOSITION: NODE local:eq-Xblackop-K
REASON: Duhamel operator for Xblack.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-phixop-K
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-phixop-K@L8113-L8113
DISPOSITION: NODE local:eq-phixop-K
REASON: Duhamel operator for phix.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Xwhite-K-final
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Xwhite-K-final@L8122-L8124
DISPOSITION: NODE local:eq-Xwhite-K-final
REASON: Final localized Xwhite equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Xblack-K-final
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Xblack-K-final@L8125-L8126
DISPOSITION: NODE local:eq-Xblack-K-final
REASON: Final localized Xblack equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-phix-K-final
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-phix-K-final@L8127-L8127
DISPOSITION: NODE local:eq-phix-K-final
REASON: Final localized phix equation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-1@L8132-L8135
DISPOSITION: NODE local:eq-Y-final-new-1
REASON: Final connection remainder forcing 1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-1p
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-1p@L8136-L8138
DISPOSITION: NODE local:eq-Y-final-new-1p
REASON: Final connection remainder forcing 1p.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-2@L8139-L8140
DISPOSITION: NODE local:eq-Y-final-new-2
REASON: Final connection remainder forcing 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-3@L8141-L8142
DISPOSITION: NODE local:eq-Y-final-new-3
REASON: Final connection remainder forcing 3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-4@L8143-L8146
DISPOSITION: NODE local:eq-Y-final-new-4
REASON: Final connection remainder forcing 4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-5
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-5@L8147-L8148
DISPOSITION: NODE local:eq-Y-final-new-5
REASON: Final connection remainder forcing 5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-6
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-6@L8149-L8151
DISPOSITION: NODE local:eq-Y-final-new-6
REASON: Final connection remainder forcing 6.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-7
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-7@L8152-L8153
DISPOSITION: NODE local:eq-Y-final-new-7
REASON: Final connection remainder forcing 7.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-8
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-8@L8154-L8156
DISPOSITION: NODE local:eq-Y-final-new-8
REASON: Final connection remainder forcing 8.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-9
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-9@L8157-L8158
DISPOSITION: NODE local:eq-Y-final-new-9
REASON: Final connection remainder forcing 9.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-10
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-10@L8159-L8160
DISPOSITION: NODE local:eq-Y-final-new-10
REASON: Final connection remainder forcing 10.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-final-new-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-final-new-1@L8166-L8170
DISPOSITION: NODE local:eq-y-final-new-1
REASON: Final Higgs remainder forcing 1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-final-new-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-final-new-2@L8171-L8175
DISPOSITION: NODE local:eq-y-final-new-2
REASON: Final Higgs remainder forcing 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-final-new-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-final-new-3@L8176-L8179
DISPOSITION: NODE local:eq-y-final-new-3
REASON: Final Higgs remainder forcing 3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-final-new-4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-final-new-4@L8180-L8183
DISPOSITION: NODE local:eq-y-final-new-4
REASON: Final Higgs remainder forcing 4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-final-new-5
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-final-new-5@L8184-L8185
DISPOSITION: NODE local:eq-y-final-new-5
REASON: Final Higgs remainder forcing 5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-final-new-6
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-final-new-6@L8186-L8187
DISPOSITION: NODE local:eq-y-final-new-6
REASON: Final Higgs remainder forcing 6.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-final-new-7
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-final-new-7@L8188-L8188
DISPOSITION: NODE local:eq-y-final-new-7
REASON: Final Higgs remainder forcing 7.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-final-new-last
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-y-final-new-last@L8189-L8189
DISPOSITION: NODE local:eq-y-final-new-last
REASON: Final Higgs remainder forcing last.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main#renormalization-check
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-main@L8192-L8192
DISPOSITION: NODE local:prop-main#renormalization-check
REASON: Check the total counterterms after adding the final rows.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-y-final-new-last#alternative-groupings
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-y-final-new-last@L8194-L8196
DISPOSITION: EXCLUDED
REASON: Discussion of a different grouping of terms; the fixed-point map uses the printed final rows.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Y-final-new-10#counterterm-origin-explanation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-Y-final-new-10@L8199-L8201
DISPOSITION: EXCLUDED
REASON: Explanatory discussion of 1/(8π) and its distinction from prior work. The finite term and its bound are active records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:section:covariant_lwp
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:covariant_lwp@L9179-L9179
DISPOSITION: EXCLUDED
REASON: Section heading; the assumptions and proposition have distinct records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:assumption-B
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:assumption-B@L9184-L9190
DISPOSITION: NODE local:assumption-B
REASON: Short horizon and Yang–Mills curvature control.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-assumption-B-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-assumption-B-bound@L9185-L9189
DISPOSITION: NODE local:eq-assumption-B-bound
REASON: Quantitative curvature loss bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:assumption-B#purpose
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:assumption-B@L9192-L9193
DISPOSITION: EXCLUDED
REASON: Prospective applications of the assumption. No separate estimate is given.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:assumption-higgs-initial
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:assumption-higgs-initial@L9194-L9202
DISPOSITION: NODE local:assumption-higgs-initial
REASON: Split Higgs initial data control.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-assumption-higgs-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-assumption-higgs-bound@L9195-L9199
DISPOSITION: NODE local:eq-assumption-higgs-bound
REASON: Higgs smooth/rough maximum bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:assumption-higgs-initial#deterministic-smallness
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:assumption-higgs-initial@L9204-L9211
DISPOSITION: NODE local:assumption-higgs-initial#deterministic-smallness
REASON: Smallness for the earlier deterministic Higgs and connection estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:e:enhanced_data_assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#e:enhanced_data_assumption@L9218-L9223
DISPOSITION: NODE e:enhanced_data_assumption
REASON: Enhanced data size and Cauchy hypotheses.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:e:enhanced_data_assumption#cauchy
KIND: display
SOURCE: Yang-Mills_Global.tex#e:enhanced_data_assumption@L9218-L9223
DISPOSITION: NODE e:enhanced_data_assumption#cauchy
REASON: Two-cutoff enhanced-data Cauchy clause.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:e:enhanced_data_assumption#uniform-size
KIND: display
SOURCE: Yang-Mills_Global.tex#e:enhanced_data_assumption@L9218-L9223
DISPOSITION: NODE e:enhanced_data_assumption#uniform-size
REASON: Uniform enhanced-data size clause.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main
KIND: proposition
SOURCE: Yang-Mills_Global.tex#local:prop-main@L9218-L9235
DISPOSITION: NODE local:prop-main
REASON: Deterministic fixed-point local well-posedness and remainder.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main#fixed-points
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-main@L9221-L9227
DISPOSITION: NODE local:prop-main#fixed-points
REASON: Fixed points and simultaneous dyadic Cauchy convergence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:e:enhanced_data_assumption#size-at-cutoff
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#e:enhanced_data_assumption@L9222-L9222
DISPOSITION: NODE e:enhanced_data_assumption#size-at-cutoff
REASON: Project the uniform size bound to a single cutoff.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main#single-cutoff-fixed-point
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-main@L9222-L9227
DISPOSITION: NODE local:prop-main#single-cutoff-fixed-point
REASON: Single-cutoff fixed point and uniqueness in the supported ball.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-main-R-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-main-R-estimate@L9228-L9235
DISPOSITION: NODE local:eq-main-R-estimate
REASON: Quantitative remainder estimates in both norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-main-R-estimate#limit-preservation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-main-R-estimate@L9228-L9234
DISPOSITION: NODE local:eq-main-R-estimate#limit-preservation
REASON: Preserve both quantitative remainder bounds in the limit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main#covariant-block-convergence
KIND: claim
SOURCE: Yang-Mills_Global.tex#local:prop-main@L9237-L9239
DISPOSITION: EXCLUDED
REASON: The corresponding negative Hölder convergence and nonlinear inequalities supply the source outputs. This further remark is explanatory.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main#proof-outline
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-main@L9241-L9243
DISPOSITION: EXCLUDED
REASON: Proof navigation, with the common-B convention and actual dependencies recorded independently.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:section:covariant-data-set
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:covariant-data-set@L9247-L9247
DISPOSITION: EXCLUDED
REASON: Section heading; the exact definitions and metric follow.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:def-enhanced-data-set#precedent
KIND: citation
SOURCE: Yang-Mills_Global.tex#local:def-enhanced-data-set@L9248-L9248
DISPOSITION: EXCLUDED
REASON: BC23 is historical precedent. The source definitions specify all stochastic entries and both carriers directly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:notation-Y-valued-objects
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:notation-Y-valued-objects@L9252-L9259
DISPOSITION: NODE local:notation-Y-valued-objects
REASON: Represented direct-sum stochastic notation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-graylinear-boldxi
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-graylinear-boldxi@L9253-L9258
DISPOSITION: NODE local:eq-graylinear-boldxi
REASON: Direct-sum noise and linear covariant fields.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:def-enhanced-data-set
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:def-enhanced-data-set@L9263-L9322
DISPOSITION: NODE local:def-enhanced-data-set
REASON: Covariant enhanced data set.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-data-set-combined
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-data-set-combined@L9264-L9275
DISPOSITION: NODE local:eq-data-set-combined
REASON: Combined covariant enhanced tuple.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-data-set-ans
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-data-set-ans@L9274-L9283
DISPOSITION: NODE local:eq-data-set-ans
REASON: Enhanced data formula ans.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-data-set-der-1
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-data-set-der-1@L9284-L9291
DISPOSITION: NODE local:eq-data-set-der-1
REASON: Enhanced data formula der-1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-data-set-der-2
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-data-set-der-2@L9292-L9297
DISPOSITION: NODE local:eq-data-set-der-2
REASON: Enhanced data formula der-2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-data-set-der-3
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-data-set-der-3@L9298-L9302
DISPOSITION: NODE local:eq-data-set-der-3
REASON: Enhanced data formula der-3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-data-set-para
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-data-set-para@L9303-L9309
DISPOSITION: NODE local:eq-data-set-para
REASON: Enhanced data formula para.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-data-set-pow-one
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-data-set-pow-one@L9310-L9316
DISPOSITION: NODE local:eq-data-set-pow-one
REASON: Enhanced data formula pow-one.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-data-set-pow-two
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-data-set-pow-two@L9317-L9321
DISPOSITION: NODE local:eq-data-set-pow-two
REASON: Enhanced data formula pow-two.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:def-data-set-norm
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:def-data-set-norm@L9327-L9349
DISPOSITION: NODE local:def-data-set-norm
REASON: Size and distance of enhanced data.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-data-set-norm
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-data-set-norm@L9329-L9341
DISPOSITION: NODE local:eq-data-set-norm
REASON: Enhanced-data size by homogeneous roots.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:def-data-set-norm#distance
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:def-data-set-norm@L9342-L9348
DISPOSITION: NODE local:def-data-set-norm#distance
REASON: Two-cutoff enhanced-data distance.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:def-data-set-norm#future-estimates
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:def-data-set-norm@L9350-L9352
DISPOSITION: EXCLUDED
REASON: Forward reference to stochastic estimates; the size and the distance are exact definitions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:section:sdet-higgsdet-sol
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:sdet-higgsdet-sol@L9355-L9355
DISPOSITION: EXCLUDED
REASON: Section heading; both estimates and proof contributions are recorded.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-higgsdet-sdet
KIND: proposition
SOURCE: Yang-Mills_Global.tex#local:prop-higgsdet-sdet@L9360-L9371
DISPOSITION: NODE local:prop-higgsdet-sdet
REASON: Deterministic components in covariant solution spaces.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-higgsdet-sol
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet-sol@L9361-L9364
DISPOSITION: NODE local:eq-higgsdet-sol
REASON: Deterministic Higgs estimate in solution spaces.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-sdet-sol
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-sdet-sol@L9365-L9370
DISPOSITION: NODE local:eq-sdet-sol
REASON: Deterministic connection estimate in solution spaces.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:prop-higgsdet-sdet#bound-comparison
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-higgsdet-sdet@L9373-L9373
DISPOSITION: EXCLUDED
REASON: Comparison of the two already-recorded right-hand sides under the chosen T and data bound; no separate consumer.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-higgsdet-sdet#small-S
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-higgsdet-sdet@L9376-L9382
DISPOSITION: NODE local:prop-higgsdet-sdet#small-S
REASON: Deterministic S factor in the Higgs estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-higgsdet-sol-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet-sol-p1@L9393-L9396
DISPOSITION: NODE local:eq-higgsdet-sol-p1
REASON: Deterministic Higgs block decomposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-higgsdet-sdet#linear-higgs-blocks
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-higgsdet-sdet@L9397-L9403
DISPOSITION: NODE local:prop-higgsdet-sdet#linear-higgs-blocks
REASON: Endpoint bound for the linear deterministic Higgs blocks.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-higgsdet-sol-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet-sol-p2@L9404-L9412
DISPOSITION: NODE local:eq-higgsdet-sol-p2
REASON: Weight shift and curvature-free deterministic Higgs forcing p2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-higgsdet-sol-p3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet-sol-p3@L9414-L9422
DISPOSITION: NODE local:eq-higgsdet-sol-p3
REASON: Weight shift and curvature-free deterministic Higgs forcing p3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-higgsdet-sol-p4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-higgsdet-sol-p4@L9424-L9433
DISPOSITION: NODE local:eq-higgsdet-sol-p4
REASON: Weight shift and curvature-free deterministic Higgs forcing p4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:eq-Sdet-sol-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Sdet-sol-p1@L9447-L9451
DISPOSITION: NODE local:eq-Sdet-sol-p1
REASON: Four Duhamel forcings for the deterministic connection block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Sdet-sol-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Sdet-sol-p2@L9453-L9460
DISPOSITION: NODE local:eq-Sdet-sol-p2
REASON: Deterministic connection block forcing p2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Sdet-sol-p3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Sdet-sol-p3@L9463-L9475
DISPOSITION: NODE local:eq-Sdet-sol-p3
REASON: Deterministic connection block forcing p3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Sdet-sol-p4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Sdet-sol-p4@L9477-L9486
DISPOSITION: NODE local:eq-Sdet-sol-p4
REASON: Deterministic connection block forcing p4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Sdet-sol-p5
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-Sdet-sol-p5@L9489-L9503
DISPOSITION: NODE local:eq-Sdet-sol-p5
REASON: Deterministic connection block forcing p5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:section:lwp-nonlinear-estimate
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:lwp-nonlinear-estimate@L9508-L9508
DISPOSITION: EXCLUDED
REASON: Section heading; the abstract block hypotheses and all nonlinear estimates are recorded.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-phireps
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-phireps@L9512-L9516
DISPOSITION: NODE local:eq-phireps
REASON: Higgs remainder without the deterministic part.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-Reps
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-Reps@L9512-L9516
DISPOSITION: NODE local:eq-Reps
REASON: Connection remainder without the deterministic part.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:assumption-nonlinear-setup
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:assumption-nonlinear-setup@L9519-L9529
DISPOSITION: NODE local:assumption-nonlinear-setup
REASON: Abstract supported block inputs for the nonlinear estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-nl-Xterms
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-nl-Xterms@L9536-L9547
DISPOSITION: NODE local:lem-nl-Xterms
REASON: Nonlinear estimate for Xterms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-Xterms
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-Xterms@L9538-L9545
DISPOSITION: NODE local:eq-nl-Xterms
REASON: Nonlinear forcing bound for Xterms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:lem-nl-Xterms#scaling-comment
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-nl-Xterms@L9557-L9562
DISPOSITION: EXCLUDED
REASON: Explains the loss relative to ideal scaling. The quantitative estimate with the actual powers is retained.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-Xterms-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-Xterms-p1@L9566-L9570
DISPOSITION: NODE local:eq-nl-Xterms-p1
REASON: nl Xterms p1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-Xterms-pc1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-Xterms-pc1@L9571-L9575
DISPOSITION: NODE local:eq-nl-Xterms-pc1
REASON: nl Xterms pc1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-Xterms-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-Xterms-p2@L9589-L9594
DISPOSITION: NODE local:eq-nl-Xterms-p2
REASON: nl Xterms p2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-Xterms-pc2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-Xterms-pc2@L9596-L9601
DISPOSITION: NODE local:eq-nl-Xterms-pc2
REASON: nl Xterms pc2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-nl-Xterms#parameter-comment
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-nl-Xterms@L9625-L9629
DISPOSITION: EXCLUDED
REASON: Discusses alternate parameter choices for estimates; the parameters used in the printed proof are kept at L9572–9575 and L9597–9600.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-nl-Xterms#alternative-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-nl-Xterms@L9631-L9636
DISPOSITION: EXCLUDED
REASON: Discusses a weaker replacement approach without an independent quantitative deliverable used in the fixed point.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-nl-Y-high-high
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-nl-Y-high-high@L9640-L9655
DISPOSITION: NODE local:lem-nl-Y-high-high
REASON: Nonlinear estimate for Y-high-high.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-Y-high-high
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-Y-high-high@L9642-L9654
DISPOSITION: NODE local:eq-nl-Y-high-high
REASON: Nonlinear forcing bound for Y-high-high.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:lem-nl-Y-high-high#summation-comment
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-nl-Y-high-high@L9683-L9692
DISPOSITION: EXCLUDED
REASON: Explains a support gain within the #63 high–high product estimate; the later active use of that estimate is recorded.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-nl-total-derivative
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-nl-total-derivative@L9697-L9711
DISPOSITION: NODE local:lem-nl-total-derivative
REASON: Nonlinear estimate for total-derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-total-derivative
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-total-derivative@L9699-L9710
DISPOSITION: NODE local:eq-nl-total-derivative
REASON: Nonlinear forcing bound for total-derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:lem-nl-stochastic-low
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-nl-stochastic-low@L9737-L9752
DISPOSITION: NODE local:lem-nl-stochastic-low
REASON: Nonlinear estimate for stochastic-low.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-stochastic-low
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-stochastic-low@L9739-L9750
DISPOSITION: NODE local:eq-nl-stochastic-low
REASON: Nonlinear forcing bound for stochastic-low.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:lem-nl-nonres
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-nl-nonres@L9781-L9796
DISPOSITION: NODE local:lem-nl-nonres
REASON: Nonlinear estimate for nonres.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-nonres
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-nonres@L9783-L9794
DISPOSITION: NODE local:eq-nl-nonres
REASON: Nonlinear forcing bound for nonres.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:lem-nl-remainders
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-nl-remainders@L9830-L9842
DISPOSITION: NODE local:lem-nl-remainders
REASON: Nonlinear estimate for remainders.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-remainders
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-remainders@L9832-L9841
DISPOSITION: NODE local:eq-nl-remainders
REASON: Nonlinear forcing bound for remainders.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:rem-nl-remainders
KIND: claim
SOURCE: Yang-Mills_Global.tex#local:rem-nl-remainders@L9844-L9846
DISPOSITION: EXCLUDED
REASON: The corresponding negative Hölder convergence and nonlinear inequalities supply the source outputs. This further remark is explanatory.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-remainders-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-remainders-p1@L9850-L9858
DISPOSITION: NODE local:eq-nl-remainders-p1
REASON: nl remainders p1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-nl-power
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-nl-power@L9904-L9920
DISPOSITION: NODE local:lem-nl-power
REASON: Nonlinear estimate for power.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-nl-power
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-nl-power@L9906-L9919
DISPOSITION: NODE local:eq-nl-power
REASON: Nonlinear forcing bound for power.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:rem-nl-power
KIND: claim
SOURCE: Yang-Mills_Global.tex#local:rem-nl-power@L9922-L9930
DISPOSITION: EXCLUDED
REASON: The corresponding negative Hölder convergence and nonlinear inequalities supply the source outputs. This further remark is explanatory.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-power-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-power-p1@L9957-L9966
DISPOSITION: NODE local:eq-power-p1
REASON: power p1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-power-type-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-power-type-p2@L9973-L9975
DISPOSITION: NODE local:eq-power-type-p2
REASON: power type p2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-power-type-p3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-power-type-p3@L9976-L9977
DISPOSITION: NODE local:eq-power-type-p3
REASON: power type p3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-power-type-p4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-power-type-p4@L9978-L9979
DISPOSITION: NODE local:eq-power-type-p4
REASON: power type p4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-power-type-p5
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-power-type-p5@L9980-L9982
DISPOSITION: NODE local:eq-power-type-p5
REASON: power type p5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-power-type-p6
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-power-type-p6@L9983-L9984
DISPOSITION: NODE local:eq-power-type-p6
REASON: power type p6.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:eq-power-type-p7
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-power-type-p7@L9985-L9986
DISPOSITION: NODE local:eq-power-type-p7
REASON: power type p7.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:lem-8pi-counterterm
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-8pi-counterterm@L10053-L10059
DISPOSITION: NODE local:lem-8pi-counterterm
REASON: Finite 1/(8π) connection term and Higgs mass estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:section:local-paracontrolled
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:local-paracontrolled@L10075-L10075
DISPOSITION: EXCLUDED
REASON: Section heading; the generic and specialized resonant estimates are recorded.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-paracontrolled
KIND: proposition
SOURCE: Yang-Mills_Global.tex#local:prop-paracontrolled@L10084-L10092
DISPOSITION: NODE local:prop-paracontrolled
REASON: Paracontrolled estimate under the background assumption.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-main-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-main-estimate@L10085-L10091
DISPOSITION: NODE local:eq-paracontrolled-main-estimate
REASON: Renormalized paracontrolled resonant product bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-paracontrolled#weight-context
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-paracontrolled@L10094-L10096
DISPOSITION: EXCLUDED
REASON: Motivates the input weight; membership checks used in the corollary are recorded separately.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-main-estimate-alternative
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-main-estimate-alternative@L10098-L10117
DISPOSITION: NODE local:eq-paracontrolled-main-estimate-alternative
REASON: Projected component version of the renormalized paracontrolled bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:rem-paracontrolled-indices
KIND: claim
SOURCE: Yang-Mills_Global.tex#local:rem-paracontrolled-indices@L10098-L10118
DISPOSITION: NODE local:rem-paracontrolled-indices
REASON: Retain the row, column and selective-contraction definitions from the remark. The analytic display is covered at local:eq-paracontrolled-main-estimate-alternative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:prop-paracontrolled#example
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-paracontrolled@L10120-L10125
DISPOSITION: EXCLUDED
REASON: Illustrative instance of the component contraction. The four actual terms are recorded in the corollary and its static calculation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-trichotomy
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-trichotomy@L10129-L10141
DISPOSITION: EXCLUDED
REASON: The individual e2 and e3 estimates are used by the retained proofs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-e1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-e1@L10132-L10137
DISPOSITION: EXCLUDED
REASON: At L10215 the manuscript copies the method of turning the minimum into a scale gain. The separate estimates e2 and e3 carry their own minima.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-e2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-e2@L10134-L10137
DISPOSITION: NODE local:eq-trichotomy-e2
REASON: trichotomy e2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-e3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-e3@L10137-L10140
DISPOSITION: NODE local:eq-trichotomy-e3
REASON: trichotomy e3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-trichotomy#extra-output-derivative-variant
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-trichotomy@L10143-L10147
DISPOSITION: EXCLUDED
REASON: Notes relevant weight endpoints and a conjectured derivative-outside potential version that the source does not use or prove. The curvature-free conclusion is retained.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-q0
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-q0@L10153-L10156
DISPOSITION: EXCLUDED
REASON: This minimum bound is the proof of e1. The two other trichotomy outputs have separate bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-r4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-r4@L10159-L10165
DISPOSITION: EXCLUDED
REASON: The printed argument is for q. L10195 uses its p counterpart via the p-only Schauder projection.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-r3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-r3@L10167-L10173
DISPOSITION: EXCLUDED
REASON: The printed argument is for q. L10200 repeats the scale comparison with a separate p bound obtained in L10195–L10199.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-r1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-r1@L10178-L10181
DISPOSITION: NODE local:eq-trichotomy-r1
REASON: trichotomy r1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-r2a
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-r2a@L10182-L10186
DISPOSITION: NODE local:eq-trichotomy-r2a
REASON: trichotomy r2a.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-r2b
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-r2b@L10187-L10189
DISPOSITION: NODE local:eq-trichotomy-r2b
REASON: trichotomy r2b.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-trichotomy-q1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-q1@L10216-L10222
DISPOSITION: NODE local:eq-trichotomy-q1
REASON: trichotomy q1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:eq-trichotomy-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-trichotomy-p1@L10231-L10237
DISPOSITION: NODE local:eq-trichotomy-p1
REASON: trichotomy p1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:object:lem-duhamel-approximation-no-F
KIND: lemma
SOURCE: Yang-Mills_Global.tex#object:lem-duhamel-approximation-no-F@L10288-L10293
DISPOSITION: NODE object:lem-duhamel-approximation-no-F
REASON: Gain for removing the curvature potential in localized Duhamel.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-X-structure
KIND: lemma
SOURCE: Yang-Mills_Global.tex#local:lem-X-structure@L10313-L10328
DISPOSITION: NODE local:lem-X-structure
REASON: Localized and summed paracontrolled structure approximation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-structure
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-structure@L10315-L10320
DISPOSITION: NODE local:eq-structure
REASON: structure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-structure-frequency-localized
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-structure-frequency-localized@L10321-L10327
DISPOSITION: NODE local:eq-structure-frequency-localized
REASON: structure frequency localized.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:lem-X-structure#localized-consumer-notice
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:lem-X-structure@L10330-L10332
DISPOSITION: EXCLUDED
REASON: Forward pointer to the localized estimate's use in §9; the localized result has its own active record.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-structure-q4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-structure-q4@L10339-L10341
DISPOSITION: NODE local:eq-structure-q4
REASON: structure q4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-structure-p4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-structure-p4@L10342-L10343
DISPOSITION: NODE local:eq-structure-p4
REASON: structure p4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-structure-p5
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-structure-p5@L10344-L10345
DISPOSITION: NODE local:eq-structure-p5
REASON: structure p5.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-structure-r0
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-structure-r0@L10380-L10387
DISPOSITION: NODE local:eq-structure-r0
REASON: structure r0.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-structure-r1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-structure-r1@L10394-L10394
DISPOSITION: NODE local:eq-structure-r1
REASON: structure r1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-structure-r2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-structure-r2@L10395-L10395
DISPOSITION: NODE local:eq-structure-r2
REASON: structure r2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-structure-r3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-structure-r3@L10396-L10396
DISPOSITION: NODE local:eq-structure-r3
REASON: structure r3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-main-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-main-p1@L10435-L10437
DISPOSITION: NODE local:eq-paracontrolled-main-p1
REASON: Paracontrolled structure-error term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-main-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-main-p2@L10438-L10440
DISPOSITION: NODE local:eq-paracontrolled-main-p2
REASON: Centered covariant resonant tensor with outside low factor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:cor-paracontrolled-specific
KIND: corollary
SOURCE: Yang-Mills_Global.tex#local:cor-paracontrolled-specific@L10487-L10504
DISPOSITION: NODE local:cor-paracontrolled-specific
REASON: Four concrete renormalized paracontrolled terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-specific-1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-specific-1@L10489-L10492
DISPOSITION: NODE local:eq-paracontrolled-specific-1
REASON: Concrete paracontrolled forcing 1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-specific-2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-specific-2@L10493-L10495
DISPOSITION: NODE local:eq-paracontrolled-specific-2
REASON: Concrete paracontrolled forcing 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-specific-3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-specific-3@L10496-L10498
DISPOSITION: NODE local:eq-paracontrolled-specific-3
REASON: Concrete paracontrolled forcing 3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-paracontrolled-specific-4
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-paracontrolled-specific-4@L10499-L10500
DISPOSITION: NODE local:eq-paracontrolled-specific-4
REASON: Concrete paracontrolled forcing 4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:cor-paracontrolled-specific#low-input-bound
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:cor-paracontrolled-specific@L10507-L10511
DISPOSITION: NODE local:cor-paracontrolled-specific#low-input-bound
REASON: Convert the deterministic and remainder block norms for the paracontrolling input.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:cor-paracontrolled-specific#counterterm-1
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:cor-paracontrolled-specific@L10515-L10538
DISPOSITION: NODE local:cor-paracontrolled-specific#counterterm-1
REASON: Static Casimir calculation for paracontrolled term 1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:cor-paracontrolled-specific#counterterm-calculation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:cor-paracontrolled-specific@L10515-L10567
DISPOSITION: NODE local:cor-paracontrolled-specific#counterterm-calculation
REASON: Static four-way paracontrolled counterterm calculation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:cor-paracontrolled-specific#counterterm-2
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:cor-paracontrolled-specific@L10540-L10549
DISPOSITION: NODE local:cor-paracontrolled-specific#counterterm-2
REASON: Static Casimir calculation for paracontrolled term 2.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:cor-paracontrolled-specific#counterterm-3
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:cor-paracontrolled-specific@L10551-L10565
DISPOSITION: NODE local:cor-paracontrolled-specific#counterterm-3
REASON: Static Casimir calculation for paracontrolled term 3.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:cor-paracontrolled-specific#counterterm-4
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:cor-paracontrolled-specific@L10567-L10567
DISPOSITION: NODE local:cor-paracontrolled-specific#counterterm-4
REASON: Static Casimir calculation for paracontrolled term 4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:section:local-proof
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:local-proof@L10570-L10570
DISPOSITION: EXCLUDED
REASON: Section heading; the fixed-point argument and local theorem proof are recorded.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-ball
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:eq-ball@L10575-L10588
DISPOSITION: NODE local:eq-ball
REASON: Five-coordinate fixed-point ball.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main#fixed-point-map
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:prop-main@L10589-L10608
DISPOSITION: NODE local:prop-main#fixed-point-map
REASON: Five-component localized Duhamel map.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main#contraction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-main@L10609-L10610
DISPOSITION: NODE local:prop-main#contraction
REASON: Uniform Lipschitz contraction in fixed data.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main#data-dependence
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-main@L10609-L10610
DISPOSITION: NODE local:prop-main#data-dependence
REASON: Uniform map dependence on the two-parameter enhanced-data metric.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:prop-main#self-map
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:prop-main@L10609-L10610
DISPOSITION: NODE local:prop-main#self-map
REASON: Close the fixed-point ball with the hierarchy and support.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:eq-main-self-map
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-main-self-map@L10611-L10625
DISPOSITION: NODE local:eq-main-self-map
REASON: Polynomial bound on the five map outputs.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: claude-opus:9880e584-87f7-4d23-98d9-3f8e984060de

ITEM: inv:local:eq-main-R-estimate#block-bound
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-main-R-estimate@L10647-L10658
DISPOSITION: NODE local:eq-main-R-estimate#block-bound
REASON: Uniform regularized weighted block remainder bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-main-R-estimate#uniform-reconstruction
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#local:eq-main-R-estimate@L10659-L10664
DISPOSITION: NODE local:eq-main-R-estimate#uniform-reconstruction
REASON: Uniform L∞ remainder from dyadic summation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:thm-covariant-local#local-assumptions
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-covariant-local@L10668-L10669
DISPOSITION: NODE main:thm-covariant-local#local-assumptions
REASON: Local assumptions for the theorem's initial data.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-localthm-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-localthm-p1@L10669-L10673
DISPOSITION: NODE local:eq-localthm-p1
REASON: Initial-class curvature weights.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:thm-covariant-local#curvature-footnote
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-covariant-local@L10669-L10669
DISPOSITION: EXCLUDED
REASON: Weaker weighted statement under local:assumption-B is contextual; the actual proof uses the sharper initial-class version at local:eq-localthm-p1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:local:eq-localthm-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-localthm-p2@L10674-L10678
DISPOSITION: NODE local:eq-localthm-p2
REASON: Soft ordinary bounds on the rough Yang–Mills background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:thm-covariant-local#enhanced-data-on-event
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-covariant-local@L10679-L10683
DISPOSITION: NODE main:thm-covariant-local#enhanced-data-on-event
REASON: Extract both enhanced-data clauses from the local event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:thm-covariant-local#event
KIND: definition
SOURCE: Yang-Mills_Global.tex#main:thm-covariant-local@L10679-L10683
DISPOSITION: NODE main:thm-covariant-local#event
REASON: Three-part local good event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:thm-covariant-local#event-size-at-cutoff
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-covariant-local@L10679-L10683
DISPOSITION: NODE main:thm-covariant-local#event-size-at-cutoff
REASON: Extract the single-cutoff size from the local event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:main:thm-covariant-local#event-tail
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:thm-covariant-local@L10684-L10688
DISPOSITION: NODE main:thm-covariant-local#event-tail
REASON: Strong probability estimate for the same local good event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/heat_foundations
REVIEWER: codex:/root/local_publication_review

ITEM: inv:object:lem-time-integration-gain#support
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:lem-time-integration-gain@L10736-L10738
DISPOSITION: NODE object:lem-time-integration-gain#support
REASON: Time support for a fixed noise tuple.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:lem-time-integration-gain
KIND: lemma
SOURCE: Yang-Mills_Global.tex#object:lem-time-integration-gain@L10724-L10734
DISPOSITION: NODE object:lem-time-integration-gain
REASON: Time integration gain for localized kernels.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:notation-moralfp
KIND: definition
SOURCE: Yang-Mills_Global.tex#objects:notation-moralfp@L10742-L10748
DISPOSITION: NODE objects:notation-moralfp
REASON: Gaussian envelopes and localized envelopes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:remark:parabolic-indicator
KIND: display
SOURCE: Yang-Mills_Global.tex#remark:parabolic-indicator@L10751-L10771
DISPOSITION: NODE remark:parabolic-indicator
REASON: Localized Gaussian envelope and composite lag scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-linear-1
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-linear-1@L10782-L10784
DISPOSITION: NODE object:eq-linear-1
REASON: Localized linear pointwise moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-linear-2
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-linear-2@L10786-L10788
DISPOSITION: NODE object:eq-linear-2
REASON: Localized linear time-integral moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:lem-linear
KIND: lemma
SOURCE: Yang-Mills_Global.tex#object:lem-linear@L10780-L10789
DISPOSITION: NODE object:lem-linear
REASON: Covariant linear stochastic object moments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:lollipop_negative_holder#composition
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:lollipop_negative_holder@L10842-L10853
DISPOSITION: NODE le:lollipop_negative_holder#composition
REASON: Pre-split stochastic convolution after forward propagation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:lollipop_negative_holder1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:lollipop_negative_holder1@L10818-L10826
DISPOSITION: NODE e:lollipop_negative_holder1
REASON: Fixed-split pointwise smoothing moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:lollipop_negative_holder#smoothing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:lollipop_negative_holder@L10855-L10895
DISPOSITION: NODE le:lollipop_negative_holder#smoothing
REASON: Fixed-split smoothing to covariant negative norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:lollipop_negative_holder2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:lollipop_negative_holder2@L10832-L10839
DISPOSITION: NODE e:lollipop_negative_holder2
REASON: Fixed-split covariant negative norm estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:lollipop_negative_holder
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:lollipop_negative_holder@L10814-L10839
DISPOSITION: NODE le:lollipop_negative_holder
REASON: Fixed-time noise with future covariant heat smoothing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:def:parametrix-approximate-objects
KIND: definition
SOURCE: Yang-Mills_Global.tex#def:parametrix-approximate-objects@L10902-L10912
DISPOSITION: NODE def:parametrix-approximate-objects
REASON: Localized stochastic parametrix approximation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-linear-approximation-L2
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-linear-approximation-L2@L10918-L10920
DISPOSITION: NODE object:eq-linear-approximation-L2
REASON: Pointwise stochastic parametrix error.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:lem-linear-approximation
KIND: lemma
SOURCE: Yang-Mills_Global.tex#object:lem-linear-approximation@L10916-L10922
DISPOSITION: NODE object:lem-linear-approximation
REASON: Approximation of covariant linear stochastic object.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:derivative-quadratic-object-non-resonant-kernel-bd
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:derivative-quadratic-object-non-resonant-kernel-bd@L10981-L10983
DISPOSITION: NODE eq:derivative-quadratic-object-non-resonant-kernel-bd
REASON: Squared kernel bound for derivative quadratic.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:quadratic-object-non-resonant-bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:quadratic-object-non-resonant-bound@L10948-L10953
DISPOSITION: NODE lemma:quadratic-object-non-resonant-bound
REASON: Centered derivative quadratic Duhamel moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:no-derivative-objects
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:no-derivative-objects@L10992-L11004
DISPOSITION: NODE lemma:no-derivative-objects
REASON: Pointwise and integrated Wick powers of degree two and three.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:xi-para-non-resonant-estimates
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:xi-para-non-resonant-estimates@L11017-L11024
DISPOSITION: NODE lemma:xi-para-non-resonant-estimates
REASON: Centered differentiated Duhamel times differentiated linear object.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:def-localized-resonance
KIND: definition
SOURCE: Yang-Mills_Global.tex#objects:def-localized-resonance@L11052-L11057
DISPOSITION: NODE objects:def-localized-resonance
REASON: Localized flat scalar variance.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:sigma-varep-localized-sum
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:sigma-varep-localized-sum@L11059-L11062
DISPOSITION: NODE eq:sigma-varep-localized-sum
REASON: Localized variance sum and support overlap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:resonance-torus-to-plane
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:resonance-torus-to-plane@L11068-L11073
DISPOSITION: NODE eq:resonance-torus-to-plane
REASON: Flat torus heat variance by Euclidean comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:resonance-torus-to-plane-derivative
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:resonance-torus-to-plane-derivative@L11078-L11082
DISPOSITION: NODE eq:resonance-torus-to-plane-derivative
REASON: Flat torus directional heat derivative variance.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:sigma-varep-approximation
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:sigma-varep-approximation@L11074-L11077
DISPOSITION: NODE eq:sigma-varep-approximation
REASON: Counterterm versus finite-time flat variance.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:res-linear-linear-intermediate-expansion
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:res-linear-linear-intermediate-expansion@L11119-L11127
DISPOSITION: NODE eq:res-linear-linear-intermediate-expansion
REASON: Covariant covariance expanded about flat transport.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:localized-quadratic-resonance-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:localized-quadratic-resonance-estimate@L11087-L11090
DISPOSITION: NODE eq:localized-quadratic-resonance-estimate
REASON: Localized renormalized covariance.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:summed-quadratic-resonance-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:summed-quadratic-resonance-estimate@L11091-L11096
DISPOSITION: NODE eq:summed-quadratic-resonance-estimate
REASON: Full renormalized quadratic covariance bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:res-linear-linear#convergence
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:res-linear-linear@L11142-L11161
DISPOSITION: NODE lemma:res-linear-linear#convergence
REASON: Mollifier-independent quadratic covariance limit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:res-linear-linear
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:res-linear-linear@L11086-L11098
DISPOSITION: NODE lemma:res-linear-linear
REASON: Localized and full power-type quadratic resonances.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-resops
KIND: definition
SOURCE: Yang-Mills_Global.tex#objects:eq-resops@L11100-L11104
DISPOSITION: NODE objects:eq-resops
REASON: Mean blocks of the connection and scalar-induced quadratic objects.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:linear-object-rotation-invariance
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:linear-object-rotation-invariance@L11177-L11182
DISPOSITION: NODE lemma:linear-object-rotation-invariance
REASON: Joint rotation invariance of connection noise convolutions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:linear-object-90-degree-rotation-invariance
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:linear-object-90-degree-rotation-invariance@L11204-L11207
DISPOSITION: NODE eq:linear-object-90-degree-rotation-invariance
REASON: Quarter-turn symmetry as joint law.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:qres-total-derivative#rotation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qres-total-derivative@L11212-L11242
DISPOSITION: NODE lemma:qres-total-derivative#rotation
REASON: First-derivative mean is a covariant bracket derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:qres-total-derivative
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:qres-total-derivative@L11166-L11172
DISPOSITION: NODE lemma:qres-total-derivative
REASON: Total derivative expression for mean connection quadratic block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:covd-philinear-times-philinear-resonance#trace-cancellation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:covd-philinear-times-philinear-resonance@L11255-L11266
DISPOSITION: NODE lemma:covd-philinear-times-philinear-resonance#trace-cancellation
REASON: Cancellation of the principal differentiated covariance.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:covd-philinear-times-philinear-resonance#lags
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:covd-philinear-times-philinear-resonance@L11267-L11315
DISPOSITION: NODE lemma:covd-philinear-times-philinear-resonance#lags
REASON: Time-weighted early- and late-lag estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:expectation-blinear-covd-philinear-philinear
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:expectation-blinear-covd-philinear-philinear@L11249-L11252
DISPOSITION: NODE eq:expectation-blinear-covd-philinear-philinear
REASON: Trace-free weighted differentiated covariance bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:covd-philinear-times-philinear-resonance#weighted-limit
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:covd-philinear-times-philinear-resonance@L11318-L11319
DISPOSITION: NODE lemma:covd-philinear-times-philinear-resonance#weighted-limit
REASON: Mollifier-independent trace-free weighted mean limit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:covd-philinear-times-philinear-resonance
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:covd-philinear-times-philinear-resonance@L11248-L11254
DISPOSITION: NODE lemma:covd-philinear-times-philinear-resonance
REASON: Trace-free differentiated mean bound and limit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:qres-estimate-sol-space#connection
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qres-estimate-sol-space@L11322-L11329
DISPOSITION: NODE lemma:qres-estimate-sol-space#connection
REASON: Connection mean in the covariant solution norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:qres-estimate-sol-space#higgs
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:qres-estimate-sol-space@L11331-L11339
DISPOSITION: NODE lemma:qres-estimate-sol-space#higgs
REASON: Scalar-induced mean in the covariant solution norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:qres-estimate-sol-space
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:qres-estimate-sol-space@L11106-L11113
DISPOSITION: NODE lemma:qres-estimate-sol-space
REASON: Renormalized quadratic means in covariant solution space.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:process-sobolev-Ltxr-intermediate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:process-sobolev-Ltxr-intermediate@L11370-L11372
DISPOSITION: NODE eq:process-sobolev-Ltxr-intermediate
REASON: Mixed stochastic and space-time norm reduction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:object-sobolev-abstract
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:object-sobolev-abstract@L11346-L11359
DISPOSITION: NODE lemma:object-sobolev-abstract
REASON: Moment transfer from derivatives to space-time suprema.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:time-regularity-kolmogorov
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:time-regularity-kolmogorov@L11396-L11406
DISPOSITION: NODE lemma:time-regularity-kolmogorov
REASON: Quantitative temporal Hölder bound for stochastic primitives.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:lem-linear#supremum-order-13
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11432-L11438
DISPOSITION: NODE object:lem-linear#supremum-order-13
REASON: Differentiated linear controls needed for the supremum argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#linear-supremum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11434-L11444
DISPOSITION: NODE object:prop-data-set#linear-supremum
REASON: Cutoff-uniform linear solution-supremum term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#linear-temporal-norm
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11445-L11458
DISPOSITION: NODE object:prop-data-set#linear-temporal-norm
REASON: Cutoff-uniform linear temporal regularity term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:eq:linear-object-solution-space-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#eq:linear-object-solution-space-estimate@L11460-L11462
DISPOSITION: NODE eq:linear-object-solution-space-estimate
REASON: Cutoff-uniform modified solution norm moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#power-quadratic
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11470-L11489
DISPOSITION: NODE object:prop-data-set#power-quadratic
REASON: Renormalized power quadratic norm and mean cutoff limit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#power-cubic
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11491-L11491
DISPOSITION: NODE object:prop-data-set#power-cubic
REASON: Renormalized power cubic contribution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#derivative-quadratics
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11493-L11502
DISPOSITION: NODE object:prop-data-set#derivative-quadratics
REASON: Single-derivative quadratic solution norms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#derivative-projections
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11503-L11505
DISPOSITION: NODE object:prop-data-set#derivative-projections
REASON: Six derivative projections of the enhanced dataset.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#para-mean
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11506-L11506
DISPOSITION: NODE object:prop-data-set#para-mean
REASON: Deterministic paracontrolled mean contribution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#para-centered
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11514-L11538
DISPOSITION: NODE object:prop-data-set#para-centered
REASON: Centered paracontrolled enhancement contribution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#size-moments
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11425-L11538
DISPOSITION: NODE object:prop-data-set#size-moments
REASON: Enhanced dataset moment after degree normalization.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#tail
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11422-L11423
DISPOSITION: NODE object:prop-data-set#tail
REASON: Gaussian tail for the whole cutoff supremum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set#simultaneous-limit
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L11539-L11549
DISPOSITION: NODE object:prop-data-set#simultaneous-limit
REASON: Almost sure simultaneous Cauchy limit of enhancement.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-data-set
KIND: proposition
SOURCE: Yang-Mills_Global.tex#object:prop-data-set@L10706-L10715
DISPOSITION: NODE object:prop-data-set
REASON: Control of the covariant enhanced dataset.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:linear-object-convergence-soft#projection
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:linear-object-convergence-soft@L11565-L11570
DISPOSITION: NODE lemma:linear-object-convergence-soft#projection
REASON: Ordinary Fourier projections of localized linear noise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:linear-object-convergence-soft#sum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#lemma:linear-object-convergence-soft@L11557-L11571
DISPOSITION: NODE lemma:linear-object-convergence-soft#sum
REASON: Ordinary spatial Hölder summability and almost sure cutoff limit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:lemma:linear-object-convergence-soft
KIND: lemma
SOURCE: Yang-Mills_Global.tex#lemma:linear-object-convergence-soft@L11553-L11555
DISPOSITION: NODE lemma:linear-object-convergence-soft
REASON: Almost sure ordinary-space linear cutoff convergence.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:lollipop_negative_holder_uniform_Kolmogorov1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:lollipop_negative_holder_uniform_Kolmogorov1@L11607-L11610
DISPOSITION: NODE e:lollipop_negative_holder_uniform_Kolmogorov1
REASON: Weighted point moments on a dyadic heat rectangle.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:lollipop_negative_holder_uniform_Kolmogorov2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:lollipop_negative_holder_uniform_Kolmogorov2@L11613-L11615
DISPOSITION: NODE e:lollipop_negative_holder_uniform_Kolmogorov2
REASON: Dyadic heat-parameter increment at fixed physical time.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:lollipop_negative_holder_uniform_Kolmogorov3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:lollipop_negative_holder_uniform_Kolmogorov3@L11616-L11619
DISPOSITION: NODE e:lollipop_negative_holder_uniform_Kolmogorov3
REASON: Dyadic increment at fixed terminal time.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:lollipop_negative_holder_uniform#rectangle
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:lollipop_negative_holder_uniform@L11607-L11659
DISPOSITION: NODE le:lollipop_negative_holder_uniform#rectangle
REASON: Two-parameter continuity on each dyadic heat rectangle.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:lollipop_negative_holder_uniform_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:lollipop_negative_holder_uniform_mid@L11593-L11600
DISPOSITION: NODE e:lollipop_negative_holder_uniform_mid
REASON: Uniform moment within one dyadic heat rectangle.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:lollipop_negative_holder_uniform
KIND: display
SOURCE: Yang-Mills_Global.tex#e:lollipop_negative_holder_uniform@L11578-L11585
DISPOSITION: NODE e:lollipop_negative_holder_uniform
REASON: Continuing-flow uniform-time covariant negative norm moment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:lollipop_negative_holder_uniform
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:lollipop_negative_holder_uniform@L11576-L11586
DISPOSITION: NODE le:lollipop_negative_holder_uniform
REASON: Uniform lollipop bound along a continuing YM flow.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:section:objects
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:objects@L10700-L10700
DISPOSITION: EXCLUDED
REASON: Navigation heading.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:section:non-resonant-estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:non-resonant-estimates@L10719-L10719
DISPOSITION: EXCLUDED
REASON: Navigation heading.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:section:non-paracontrolled-resonant
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:non-paracontrolled-resonant@L11046-L11046
DISPOSITION: EXCLUDED
REASON: Navigation heading.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:section:estimate-enhanced-dataset-final
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:estimate-enhanced-dataset-final@L11342-L11342
DISPOSITION: EXCLUDED
REASON: Navigation heading.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#overview
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L10702-L10705
DISPOSITION: EXCLUDED
REASON: Section overview and announcement of its main proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#fixed-background
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L10717-L10721
DISPOSITION: NODE object:prop-data-set, object:lem-linear
REASON: Shared fixed-background convention and scope of §9.1.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#lossfactor-recall
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L10773-L10778
DISPOSITION: NODE object:eq-linear-1, object:eq-linear-2
REASON: Loss factor recalled from the earlier dyadic-kernel section and carried by the early moment contracts.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#linear-increment-import
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L10791-L10793
DISPOSITION: NODE object:eq-linear-2, object:prop-data-set#linear-temporal-norm
REASON: The frequency gain at m=0 motivates the modified-solution-space temporal term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#parametrix-notation
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L10899-L10900
DISPOSITION: NODE def:parametrix-approximate-objects
REASON: Clarifies the localized flat kernel and flattened cutoff notation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#time-integration-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L10736-L10738
DISPOSITION: NODE object:lem-time-integration-gain#support, object:lem-time-integration-gain
REASON: Derive the support length, then use Cauchy–Schwarz and Tonelli.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#linear-moments-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L10795-L10809
DISPOSITION: NODE object:eq-linear-1, object:eq-linear-2
REASON: First-chaos variance calculation and distinct time-integrated variance gain.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#parametrix-error-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L10922-L10945
DISPOSITION: NODE object:eq-linear-approximation-L2
REASON: Only orders zero and one are claimed. Compare deterministic kernels using the exact weighted parametrix estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#derivative-quadratic-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L10954-L10989
DISPOSITION: NODE eq:derivative-quadratic-object-non-resonant-kernel-bd, lemma:quadratic-object-non-resonant-bound
REASON: Wick/isometry reduction and deterministic kernel estimate; retain omitted maximum-scale cases and the printed derivative range.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#wick-powers-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11005-L11015
DISPOSITION: NODE lemma:no-derivative-objects
REASON: Point and increment proof printed for the cubic; quadratic proof is by analogy.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#two-derivative-wick-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11025-L11044
DISPOSITION: NODE lemma:xi-para-non-resonant-estimates
REASON: Localized convolution and separate amplitude and time-support scales.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#flat-covariance-identities
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11059-L11082
DISPOSITION: NODE eq:sigma-varep-localized-sum, eq:resonance-torus-to-plane, eq:sigma-varep-approximation, eq:resonance-torus-to-plane-derivative
REASON: Flat overlap, sum and two distinct Euclidean Gaussian square calculations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#covariance-expansion-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11119-L11140
DISPOSITION: NODE eq:res-linear-linear-intermediate-expansion, eq:localized-quadratic-resonance-estimate
REASON: Separate exact flat isometric-transport covariance from two weighted parametrix errors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#full-covariance-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11142-L11162
DISPOSITION: NODE eq:summed-quadratic-resonance-estimate, lemma:res-linear-linear#convergence
REASON: Separate comparable-scale remainder and flat finite-time subtraction; retain the two convergence arguments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#joint-rotation-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11183-L11201
DISPOSITION: NODE lemma:linear-object-rotation-invariance
REASON: Rotated white noise and operator commutation give a joint field law.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#mean-connection-derivative-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11203-L11243
DISPOSITION: NODE eq:linear-object-90-degree-rotation-invariance, lemma:qres-total-derivative#rotation, lemma:qres-total-derivative
REASON: Specialize the law and apply it to the derivative covariance with both covariance product-rule terms.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#trace-free-mean-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11255-L11319
DISPOSITION: NODE lemma:covd-philinear-times-philinear-resonance#trace-cancellation, lemma:covd-philinear-times-philinear-resonance#lags, lemma:covd-philinear-times-philinear-resonance#weighted-limit
REASON: Trace cancellation, early and late lag bounds and the separately omitted weighted cutoff limit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#stochastic-sobolev-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11360-L11392
DISPOSITION: NODE eq:process-sobolev-Ltxr-intermediate, lemma:object-sobolev-abstract
REASON: Mixed norm, temporal Sobolev, covariant spatial GNS and scope for the abstract p and q constants.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#time-continuity-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11407-L11414
DISPOSITION: NODE lemma:time-regularity-kolmogorov, external:Stroock2ed#kolmogorov-continuity
REASON: High-moment continuity with a positive exponent margin and low-moment comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#assumption-B-recall
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11416-L11420
DISPOSITION: NODE eq:linear-object-solution-space-estimate, object:prop-data-set
REASON: Use the fixed-background small-loss guard in the remainder of the enhancement proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#linear-milestone-proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11425-L11462
DISPOSITION: NODE object:lem-linear#supremum-order-13, object:prop-data-set#linear-supremum, object:prop-data-set#linear-temporal-norm, eq:linear-object-solution-space-estimate
REASON: The supremum branch needs order 13 and the primitive branch uses order 10. The joined early output feeds §9.4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#cutoff-count
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11463-L11464
DISPOSITION: NODE object:prop-data-set#linear-supremum, object:prop-data-set#linear-temporal-norm, object:prop-data-set#power-quadratic, object:prop-data-set#para-centered
REASON: A tuple stabilizes past the cutoff corresponding to its largest lag frequency, leaving at most logarithmic multiplicity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#uniform-lollipop-first-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11588-L11593
DISPOSITION: NODE e:lollipop_negative_holder_uniform
REASON: Reduce first derivative to the zeroth-order smoothing on a fraction of the outgoing lag.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#uniform-lollipop-process
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11602-L11606
DISPOSITION: NODE le:lollipop_negative_holder_uniform#rectangle
REASON: Define the scalar-norm process X(s,t) on the dyadic rectangle, with the two distinct directions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:stochastic-enhancement#uniform-lollipop-dyadic-sum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#section:objects@L11593-L11600
DISPOSITION: NODE e:lollipop_negative_holder_uniform_mid, e:lollipop_negative_holder_uniform
REASON: Sum the dyadic heat rectangles and choose lower moment orders by the indicated comparison at L11659.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:wiener-isometry
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:wiener-isometry@L10795-L10808
DISPOSITION: NODE ext:wiener-isometry
REASON: Wiener integral variance and covariance identity.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:wiener-chaos-isometry
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:wiener-chaos-isometry@L10954-L10963
DISPOSITION: NODE ext:wiener-chaos-isometry
REASON: Multiple Wiener integral and symmetrized chaos isometry.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:wick-expansion
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:wick-expansion@L11470-L11495
DISPOSITION: NODE ext:wick-expansion
REASON: Wick projection and Gaussian contraction formulas.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:gaussian-hypercontractivity
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:gaussian-hypercontractivity@L10954-L10955
DISPOSITION: NODE ext:gaussian-hypercontractivity
REASON: Fixed homogeneous Gaussian chaos moment growth.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:orthogonal-white-noise-law
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:orthogonal-white-noise-law@L11184-L11196
DISPOSITION: NODE ext:orthogonal-white-noise-law
REASON: Orthogonal invariance of a jointly isotropic Gaussian noise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:external:Stroock2ed#kolmogorov-continuity
KIND: citation
SOURCE: external:Stroock2ed#kolmogorov-continuity
DISPOSITION: NODE external:Stroock2ed#kolmogorov-continuity
REASON: Kolmogorov continuity and Hölder estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:bernstein-Lp-Linfty
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:bernstein-Lp-Linfty@L11565-L11570
DISPOSITION: NODE ext:bernstein-Lp-Linfty
REASON: Bernstein from finite spatial Lp to L∞.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:lag-gaussian-convolution
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:lag-gaussian-convolution@L10764-L10769
DISPOSITION: NODE ext:lag-gaussian-convolution
REASON: Spatial Gaussian convolution and lag overlap.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:lag-support-cauchy-schwarz-tonelli
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:lag-support-cauchy-schwarz-tonelli@L10736-L10738
DISPOSITION: NODE ext:lag-support-cauchy-schwarz-tonelli
REASON: Cauchy–Schwarz on time support followed by Tonelli.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:gaussian-block-time-interpolation
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:gaussian-block-time-interpolation@L11565-L11571
DISPOSITION: NODE ext:gaussian-block-time-interpolation
REASON: Moment interpolation and temporal embedding on a bounded time interval.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:kolmogorov-rectangle
KIND: external
SOURCE: Yang-Mills_Global.tex#ext:kolmogorov-rectangle@L11602-L11606
DISPOSITION: NODE ext:kolmogorov-rectangle
REASON: Quantitative continuity on a two-parameter rectangle.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/root_moments_review/enhancement
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:section:objects-paracontrolled
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:objects-paracontrolled@L11664-L11664
DISPOSITION: EXCLUDED
REASON: Section heading. The numbered results and substantive proof steps have individual entries.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-dduhlin-dlin-main
KIND: proposition
SOURCE: Yang-Mills_Global.tex#object:prop-dduhlin-dlin-main@L11668-L11678
DISPOSITION: NODE object:prop-dduhlin-dlin-main
REASON: Renormalized mean of the differentiated Duhamel high×high tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-dlin-main
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-dlin-main@L11670-L11670
DISPOSITION: NODE object:prop-dduhlin-dlin-main
REASON: Renormalized mean of the differentiated Duhamel high×high tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:scope:stochastic-normalization-remark
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#scope:stochastic-normalization-remark@L11682-L11684
DISPOSITION: EXCLUDED
REASON: Explains the cutoff-independence strategy and its role in the local theory. The actual arguments have their own nodes.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:prop-quadratic-dlin
KIND: proposition
SOURCE: Yang-Mills_Global.tex#objects:prop-quadratic-dlin@L11687-L11695
DISPOSITION: NODE objects:prop-quadratic-dlin
REASON: Renormalized Duhamel-quadratic against covariant derivative, cutoff-uniform.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-main
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-main@L11689-L11689
DISPOSITION: NODE objects:prop-quadratic-dlin
REASON: Renormalized Duhamel-quadratic against covariant derivative, cutoff-uniform.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:scope:stochastic-projection-roadmap
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#scope:stochastic-projection-roadmap@L11697-L11704
DISPOSITION: NODE objects:cor-xi-der
REASON: Identifies the concrete stochastic objects and the downstream paracontrolled consumers.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:lem-dduhlin-dlin
KIND: lemma
SOURCE: Yang-Mills_Global.tex#object:lem-dduhlin-dlin@L11706-L11717
DISPOSITION: NODE object:lem-dduhlin-dlin
REASON: Parametrix replacement of the covariant mean tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-lin
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-lin@L11708-L11708
DISPOSITION: NODE object:lem-dduhlin-dlin
REASON: Parametrix replacement of the covariant mean tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-lin-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-lin-p1@L11725-L11725
DISPOSITION: NODE object:lem-dduhlin-dlin#covariance
REASON: White-noise pairing formula for the covariant mean tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-lin-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-lin-p2@L11732-L11732
DISPOSITION: NODE object:lem-dduhlin-dlin#replace
REASON: Replacement of the three covariant kernels by transported flat kernels.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-lin-p3
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-lin-p3@L11744-L11744
DISPOSITION: NODE object:lem-dduhlin-dlin#replace
REASON: Replacement of the three covariant kernels by transported flat kernels.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-lin-p4
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-lin-p4@L11754-L11754
DISPOSITION: NODE object:lem-dduhlin-dlin#transport
REASON: Triangle transport replacement with logarithmic loss.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-lin-p5
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-lin-p5@L11770-L11770
DISPOSITION: NODE object:lem-dduhlin-dlin#transport
REASON: Triangle transport replacement with logarithmic loss.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-lin-p6
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-lin-p6@L11779-L11779
DISPOSITION: NODE object:lem-dduhlin-dlin#isometry
REASON: Cancellation of the common transport against Cov_𝒴.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-lin-p7
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-lin-p7@L11787-L11787
DISPOSITION: NODE object:lem-dduhlin-dlin#local-cutoff
REASON: Removal of the spatial transport cutoff.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:lem-explicit-integrals
KIND: lemma
SOURCE: Yang-Mills_Global.tex#object:lem-explicit-integrals@L11808-L11818
DISPOSITION: NODE object:lem-explicit-integrals
REASON: Explicit flat high×high integrals and the finite counterterm C₀.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals@L11810-L11810
DISPOSITION: NODE object:lem-explicit-integrals
REASON: Explicit flat high×high integrals and the finite counterterm C₀.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals-p0
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals-p0@L11833-L11833
DISPOSITION: NODE object:lem-explicit-integrals#flat-semigroup
REASON: Flat semigroup composition and lag integration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals-p0a
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals-p0a@L11846-L11846
DISPOSITION: NODE object:lem-explicit-integrals#flat-coefficient
REASON: Diagonal flat coefficient and reduction to three scalar estimates.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals-p0b
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals-p0b@L11847-L11847
DISPOSITION: NODE object:lem-explicit-integrals#periodization-rate
REASON: Quantitative rate of the flat periodization remainder.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals-p1@L11851-L11852
DISPOSITION: NODE object:eq-explicit-integrals-p1
REASON: Time integration by parts against the mollifier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals-p2@L11853-L11853
DISPOSITION: NODE object:eq-explicit-integrals-p2
REASON: Non-comparable dyadic sector and the constant C₂.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals-r1
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals-r1@L11854-L11854
DISPOSITION: NODE object:eq-explicit-integrals-r1
REASON: Truncated logarithm error.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:local:eq-explicit-integrals-q1
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-explicit-integrals-q1@L11863-L11863
DISPOSITION: NODE object:eq-explicit-integrals-p1
REASON: Time integration by parts against the mollifier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:local:eq-explicit-integrals-q2
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-explicit-integrals-q2@L11866-L11866
DISPOSITION: NODE object:eq-explicit-integrals-p1
REASON: Time integration by parts against the mollifier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:local:eq-explicit-integrals-q3
KIND: display
SOURCE: Yang-Mills_Global.tex#local:eq-explicit-integrals-q3@L11870-L11870
DISPOSITION: NODE object:eq-explicit-integrals-p1
REASON: Time integration by parts against the mollifier.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals-p3
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals-p3@L11888-L11888
DISPOSITION: NODE object:eq-explicit-integrals-p2
REASON: Non-comparable dyadic sector and the constant C₂.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals-p4
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals-p4@L11900-L11900
DISPOSITION: NODE object:eq-explicit-integrals-p2
REASON: Non-comparable dyadic sector and the constant C₂.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-explicit-integrals-p5
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-explicit-integrals-p5@L11902-L11902
DISPOSITION: NODE object:eq-explicit-integrals-p2
REASON: Non-comparable dyadic sector and the constant C₂.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:lem-dduhlin-dlin-crude
KIND: lemma
SOURCE: Yang-Mills_Global.tex#object:lem-dduhlin-dlin-crude@L11937-L11944
DISPOSITION: NODE object:lem-dduhlin-dlin-crude
REASON: Crude bound for the unrenormalized mean tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-dlin-crude
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-dlin-crude@L11939-L11939
DISPOSITION: NODE object:lem-dduhlin-dlin-crude
REASON: Crude bound for the unrenormalized mean tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-dduhlin-dlin-crude-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-dduhlin-dlin-crude-p1@L11956-L11956
DISPOSITION: NODE object:lem-dduhlin-dlin-crude
REASON: Crude bound for the unrenormalized mean tensor.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-deterministic-and-linear
KIND: lemma
SOURCE: Yang-Mills_Global.tex#objects:lem-deterministic-and-linear@L11969-L11977
DISPOSITION: NODE objects:lem-deterministic-and-linear
REASON: Deterministic multiplier times a linear block in negative temporal Hölder norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-deterministic-and-linear
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-deterministic-and-linear@L11971-L11971
DISPOSITION: NODE objects:lem-deterministic-and-linear
REASON: Deterministic multiplier times a linear block in negative temporal Hölder norm.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-deterministic-and-linear-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-deterministic-and-linear-p1@L11985-L11985
DISPOSITION: NODE objects:lem-deterministic-and-linear#increment
REASON: Isometry and L¹/L^∞ kernel bound for the deterministic-times-linear primitive.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-quadratic-dlin-decomposition-original
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-quadratic-dlin-decomposition-original@L12016-L12016
DISPOSITION: NODE objects:prop-quadratic-dlin#chaos
REASON: Three-Gaussian decomposition into a centered cubic and three independent-copy contractions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-quadratic-dlin-decomposition-nonres
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-quadratic-dlin-decomposition-nonres@L12017-L12017
DISPOSITION: NODE objects:prop-quadratic-dlin#chaos
REASON: Three-Gaussian decomposition into a centered cubic and three independent-copy contractions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-quadratic-dlin-decomposition-12
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-quadratic-dlin-decomposition-12@L12018-L12018
DISPOSITION: NODE objects:prop-quadratic-dlin#chaos
REASON: Three-Gaussian decomposition into a centered cubic and three independent-copy contractions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-quadratic-dlin-decomposition-13
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-quadratic-dlin-decomposition-13@L12019-L12019
DISPOSITION: NODE objects:prop-quadratic-dlin#chaos
REASON: Three-Gaussian decomposition into a centered cubic and three independent-copy contractions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:eq-quadratic-dlin-decomposition-23
KIND: display
SOURCE: Yang-Mills_Global.tex#object:eq-quadratic-dlin-decomposition-23@L12021-L12021
DISPOSITION: NODE objects:prop-quadratic-dlin#chaos
REASON: Three-Gaussian decomposition into a centered cubic and three independent-copy contractions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-nonres
KIND: lemma
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-nonres@L12042-L12050
DISPOSITION: NODE objects:lem-quadratic-dlin-nonres
REASON: Non-resonant (Wick cubic) block estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-nonres
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-nonres@L12044-L12044
DISPOSITION: NODE objects:lem-quadratic-dlin-nonres
REASON: Non-resonant (Wick cubic) block estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-nonres-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-nonres-p1@L12053-L12057
DISPOSITION: NODE objects:lem-quadratic-dlin-nonres-p1
REASON: Fixed-time L² bound of the Wick cubic block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-nonres-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-nonres-p2@L12058-L12064
DISPOSITION: NODE objects:lem-quadratic-dlin-nonres-p2
REASON: Time-primitive increment bound of the Wick cubic block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-12-resonance
KIND: lemma
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-12-resonance@L12097-L12106
DISPOSITION: NODE objects:lem-quadratic-dlin-12-resonance
REASON: Contraction between the first and second objects.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-12-resonance
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-12-resonance@L12099-L12099
DISPOSITION: NODE objects:lem-quadratic-dlin-12-resonance
REASON: Contraction between the first and second objects.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-13-resonance
KIND: lemma
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-13-resonance@L12137-L12144
DISPOSITION: NODE objects:lem-quadratic-dlin-13-resonance
REASON: Contraction between the first and third objects (block estimate).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-13-resonance-1
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-13-resonance-1@L12148-L12151
DISPOSITION: NODE objects:eq-quadratic-dlin-13-resonance-1
REASON: Fixed-time L² bound of the 13-contraction block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-13-resonance-2
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-13-resonance-2@L12152-L12158
DISPOSITION: NODE objects:eq-quadratic-dlin-13-resonance-2
REASON: Time-primitive increment bound of the 13-contraction block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-13-resonance-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-13-resonance-p1@L12177-L12177
DISPOSITION: NODE objects:eq-quadratic-dlin-13-resonance-1
REASON: Fixed-time L² bound of the 13-contraction block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-13-resonance-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-13-resonance-p2@L12178-L12178
DISPOSITION: NODE objects:eq-quadratic-dlin-13-resonance-1
REASON: Fixed-time L² bound of the 13-contraction block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-23
KIND: lemma
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-23@L12213-L12223
DISPOSITION: NODE objects:lem-quadratic-dlin-23
REASON: Renormalized contraction between the second and third objects.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-23
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-23@L12215-L12215
DISPOSITION: NODE objects:lem-quadratic-dlin-23
REASON: Renormalized contraction between the second and third objects.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-q1
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-q1@L12230-L12230
DISPOSITION: NODE objects:lem-quadratic-dlin-23#decomposition
REASON: Add-and-subtract split of the 23-contraction into q1–q4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-q2
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-q2@L12232-L12232
DISPOSITION: NODE objects:lem-quadratic-dlin-23#decomposition
REASON: Add-and-subtract split of the 23-contraction into q1–q4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-q3
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-q3@L12234-L12234
DISPOSITION: NODE objects:lem-quadratic-dlin-23#decomposition
REASON: Add-and-subtract split of the 23-contraction into q1–q4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-q4
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-q4@L12236-L12236
DISPOSITION: NODE objects:lem-quadratic-dlin-23#decomposition
REASON: Add-and-subtract split of the 23-contraction into q1–q4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-q1a
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-q1a@L12242-L12242
DISPOSITION: NODE objects:lem-quadratic-dlin-23#q1
REASON: High-M Duhamel term: own kernel bounds, time gain and summation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-q1b
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-q1b@L12249-L12249
DISPOSITION: NODE objects:lem-quadratic-dlin-23#q1
REASON: High-M Duhamel term: own kernel bounds, time gain and summation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-23-resonance-q1c
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-23-resonance-q1c@L12268-L12268
DISPOSITION: NODE objects:lem-quadratic-dlin-23#q1
REASON: High-M Duhamel term: own kernel bounds, time gain and summation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-23-resonance-q1d
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-23-resonance-q1d@L12269-L12269
DISPOSITION: NODE objects:lem-quadratic-dlin-23#q1
REASON: High-M Duhamel term: own kernel bounds, time gain and summation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-quadratic-dlin-p8
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-quadratic-dlin-p8@L12324-L12324
DISPOSITION: NODE objects:lem-quadratic-dlin-23#q4
REASON: Renormalized covariance residual times the original linear field.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:cor-xi-der
KIND: corollary
SOURCE: Yang-Mills_Global.tex#objects:cor-xi-der@L12359-L12378
DISPOSITION: NODE objects:cor-xi-der
REASON: Six renormalized differentiated quadratic objects.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:eq-xi-der
KIND: display
SOURCE: Yang-Mills_Global.tex#objects:eq-xi-der@L12369-L12369
DISPOSITION: NODE objects:cor-xi-der, objects:cor-xi-der#projection-1, objects:cor-xi-der#projection-2, objects:cor-xi-der#projection-3, objects:cor-xi-der#projection-4, objects:cor-xi-der#projection-5, objects:cor-xi-der#projection-6
REASON: Full six-component joint bound and limit, with their distinct projections.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-dduhlin-dlin-main#uniform
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-dduhlin-dlin-main@L11926-L11931
DISPOSITION: NODE object:prop-dduhlin-dlin-main#uniform
REASON: Summation of the parametrix replacement errors by maximal scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:object:prop-dduhlin-dlin-main#stabilized-tail
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#object:prop-dduhlin-dlin-main@L11932-L11932
DISPOSITION: NODE object:prop-dduhlin-dlin-main#stabilized-tail
REASON: Cutoff stabilization and ε-rate of the summed covariant replacement errors.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:prop-quadratic-dlin#contraction-map
KIND: definition
SOURCE: Yang-Mills_Global.tex#local:prop-paracontrolled@L10085-L10085
DISPOSITION: NODE objects:prop-quadratic-dlin#contraction-map
REASON: Basis-independent linear contraction 𝒦.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:prop-quadratic-dlin#centered
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:prop-quadratic-dlin@L12348-L12355
DISPOSITION: NODE objects:prop-quadratic-dlin#centered
REASON: Summed centered cubic with cutoff supremum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:prop-quadratic-dlin#contraction-13-sum
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:prop-quadratic-dlin@L12348-L12355
DISPOSITION: NODE objects:prop-quadratic-dlin#contraction-13-sum
REASON: Summed 13-contraction with cutoff supremum.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:prop-quadratic-dlin#assembly
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:prop-quadratic-dlin@L12348-L12355
DISPOSITION: NODE objects:prop-quadratic-dlin#assembly
REASON: Assembly of the four terms and common full-measure event.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-12-resonance#trace
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-12-resonance@L12108-L12131
DISPOSITION: NODE objects:lem-quadratic-dlin-12-resonance#trace
REASON: Weighted Schauder bound of the trace-free differentiated mean times the linear block.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-12-resonance#weighted-limit
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-12-resonance@L12131-L12131
DISPOSITION: NODE objects:lem-quadratic-dlin-12-resonance#weighted-limit
REASON: Almost sure limit of the 12-contraction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-13-resonance#pairing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-13-resonance@L12159-L12201
DISPOSITION: NODE objects:lem-quadratic-dlin-13-resonance#pairing
REASON: Single-pair kernel of the 13-contraction with L^∞ and L¹ bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-23#q2
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-23@L12293-L12298
DISPOSITION: NODE objects:lem-quadratic-dlin-23#q2
REASON: High-M subtracted term via the crude mean and deterministic-times-linear.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-23#q3
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-23@L12300-L12320
DISPOSITION: NODE objects:lem-quadratic-dlin-23#q3
REASON: Low-M structure error via the #64 frequency-localized estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:objects:lem-quadratic-dlin-23#q4-adjacent-cutoff
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-23@L12343-L12343
DISPOSITION: NODE objects:lem-quadratic-dlin-23#q4-adjacent-cutoff
REASON: Adjacent dyadic cutoff assembly for q4.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:lie-bracket-alternating
KIND: external
SOURCE: Yang-Mills_Global.tex#objects:cor-xi-der@L12393-L12393
DISPOSITION: NODE ext:lie-bracket-alternating
REASON: Explicit use of Lie-bracket skew symmetry in the component projection checks.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-stochastic-integration
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:scope:stochastic-contraction-L
KIND: definition
SOURCE: Yang-Mills_Global.tex#objects:lem-quadratic-dlin-23@L12326-L12328
DISPOSITION: NODE objects:lem-quadratic-dlin-23#q4
REASON: The deterministic contraction field L in the renormalized q4 argument.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-stochastic-integration
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:scope:stochastic-time-product-alternative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#objects:lem-deterministic-and-linear@L11979-L11981
DISPOSITION: EXCLUDED
REASON: Alternative time-product remark. The proof actually uses the direct kernel moment calculation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-stochastic-integration
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:scope:stochastic-copy-notation
KIND: definition
SOURCE: Yang-Mills_Global.tex#objects:prop-quadratic-dlin@L12036-L12038
DISPOSITION: NODE objects:prop-quadratic-dlin#chaos
REASON: Distinguish integration over the independent copy from the original Gaussian field.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-stochastic-integration
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:summable-increments-as-convergence
KIND: external
SOURCE: external:standard#summable-increments-as-convergence
DISPOSITION: NODE ext:summable-increments-as-convergence
REASON: Almost sure convergence from L¹-summable increments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-66
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:main:prop-YM-connection-decay-mechanism#local-admissibility
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:prop-YM-connection-decay-mechanism@L2205-L2209
DISPOSITION: NODE main:prop-YM-connection-decay-mechanism#local-admissibility
REASON: Derive the analytic background requirement at the original horizon from the printed premise.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-refined-integration
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:main:prop-YM-connection-decay-mechanism
KIND: proposition
SOURCE: Yang-Mills_Global.tex#main:prop-YM-connection-decay-mechanism@L2205-L2222
DISPOSITION: NODE main:prop-YM-connection-decay-mechanism
REASON: Decay mechanism near Yang–Mills connections.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:close_to_YM_average
KIND: display
SOURCE: Yang-Mills_Global.tex#e:close_to_YM_average@L2208-L2208
DISPOSITION: NODE main:prop-YM-connection-decay-mechanism
REASON: Decay mechanism near Yang–Mills connections.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decay_mechanism_F_lower_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decay_mechanism_F_lower_bound@L2213-L2213
DISPOSITION: NODE main:prop-YM-connection-decay-mechanism
REASON: Decay mechanism near Yang–Mills connections.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decay_mechanism_interval
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decay_mechanism_interval@L2218-L2218
DISPOSITION: NODE main:prop-YM-connection-decay-mechanism
REASON: Decay mechanism near Yang–Mills connections.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:sec:improved_stochastic_estimates
KIND: heading
SOURCE: Yang-Mills_Global.tex#sec:improved_stochastic_estimates@L12410-L12410
DISPOSITION: EXCLUDED
REASON: Section heading. The numbered results and substantive proof steps have individual entries.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:notation:tstop
KIND: definition
SOURCE: Yang-Mills_Global.tex#notation:tstop@L12423-L12426
DISPOSITION: NODE notation:tstop
REASON: Stopping time with one allowed background jump.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:jump_heat_kernel_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:jump_heat_kernel_bound@L12431-L12431
DISPOSITION: NODE notation:tstop#compose-p, notation:tstop#compose-q
REASON: The display gives distinct scalar diamagnetic and curvature Gaussian bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:jump_heat_kernel_bound_derivatives
KIND: display
SOURCE: Yang-Mills_Global.tex#e:jump_heat_kernel_bound_derivatives@L12435-L12442
DISPOSITION: NODE e:jump_heat_kernel_bound_derivatives
REASON: Terminal (outgoing) derivatives of the glued curvature kernel.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:curl_square_expectation_smoothB
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:curl_square_expectation_smoothB@L12450-L12461
DISPOSITION: NODE le:curl_square_expectation_smoothB
REASON: Expected squared curl and divergence of the smoothed linear object, smooth background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:curl_square_expectation_smoothB
KIND: display
SOURCE: Yang-Mills_Global.tex#e:curl_square_expectation_smoothB@L12455-L12455
DISPOSITION: NODE le:curl_square_expectation_smoothB
REASON: Expected squared curl and divergence of the smoothed linear object, smooth background.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:remark:curl_square_expectation_smoothB
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#remark:curl_square_expectation_smoothB@L12462-L12462
DISPOSITION: NODE remark:curl_square_expectation_smoothB#energy
REASON: Records the dissipation identity and the piecewise trace question.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:uh_equ
KIND: display
SOURCE: Yang-Mills_Global.tex#e:uh_equ@L12489-L12489
DISPOSITION: NODE le:curl_square_expectation_smoothB#rotation-duality
REASON: Rotation in law and Wiener duality for the squared curl.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_duhamel
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_duhamel@L12498-L12498
DISPOSITION: NODE le:curl_square_expectation_smoothB#forcing
REASON: Scalar curl equation and Gronwall-free last-forcing-time bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:curl_square_expectation_smoothB_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:curl_square_expectation_smoothB_mid@L12512-L12512
DISPOSITION: NODE le:curl_square_expectation_smoothB#curvature-errors
REASON: Hölder split of the curvature-derivative forcing before and after σ.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:uh_bound
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:uh_bound@L12521-L12541
DISPOSITION: NODE le:uh_bound
REASON: Smoothing and weighted energy bounds for the dual forced solution u_h.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:uh_estimate_lem
KIND: display
SOURCE: Yang-Mills_Global.tex#e:uh_estimate_lem@L12525-L12525
DISPOSITION: NODE e:uh_estimate_lem
REASON: The separately stated display `e:uh_estimate_lem` in le:uh_bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:4d962c74-bf7b-4e68-8c1f-27ed9166a498

ITEM: inv:e:uh_derivative_estimate1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:uh_derivative_estimate1@L12531-L12531
DISPOSITION: NODE e:uh_derivative_estimate1
REASON: The separately stated display `e:uh_derivative_estimate1` in le:uh_bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:4d962c74-bf7b-4e68-8c1f-27ed9166a498

ITEM: inv:e:uh_derivative_estimate2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:uh_derivative_estimate2@L12537-L12537
DISPOSITION: NODE e:uh_derivative_estimate2
REASON: The separately stated display `e:uh_derivative_estimate2` in le:uh_bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:4d962c74-bf7b-4e68-8c1f-27ed9166a498

ITEM: inv:e:uh_bound_mid1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:uh_bound_mid1@L12555-L12555
DISPOSITION: NODE le:uh_bound#weighted-energy
REASON: Backward-kernel weighted energy estimate for D_B u_h.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:curl_square_expectation
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:curl_square_expectation@L12570-L12593
DISPOSITION: NODE le:curl_square_expectation
REASON: Expected squared curl and divergence, rough gauge background with a jump at σ.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_mod_last_term
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_mod_last_term@L12606-L12606
DISPOSITION: NODE le:curl_square_expectation#jump
REASON: Curl jump at σ and its outgoing smoothing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_mod_1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_mod_1@L12612-L12612
DISPOSITION: NODE le:curl_square_expectation#jump
REASON: Curl jump at σ and its outgoing smoothing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_mod_2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_mod_2@L12615-L12615
DISPOSITION: NODE le:curl_square_expectation#jump
REASON: Curl jump at σ and its outgoing smoothing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_mod_3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_mod_3@L12616-L12616
DISPOSITION: NODE le:curl_square_expectation#jump
REASON: Curl jump at σ and its outgoing smoothing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:DB_FB_expansion
KIND: display
SOURCE: Yang-Mills_Global.tex#e:DB_FB_expansion@L12632-L12632
DISPOSITION: NODE le:curl_square_expectation#curvature-split
REASON: Smooth/rough curvature expansion and the first two error pieces.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_mod_2_1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_mod_2_1@L12637-L12637
DISPOSITION: NODE le:curl_square_expectation#curvature-split
REASON: Smooth/rough curvature expansion and the first two error pieces.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_mod_2_2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_mod_2_2@L12640-L12640
DISPOSITION: NODE le:curl_square_expectation#curvature-split
REASON: Smooth/rough curvature expansion and the first two error pieces.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_mod_2_3
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_mod_2_3@L12643-L12643
DISPOSITION: NODE le:curl_square_expectation#source-derivative
REASON: The third curvature error requires integration by parts in the source variable.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_mod_2_31
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_mod_2_31@L12653-L12653
DISPOSITION: NODE le:curl_square_expectation#source-derivative
REASON: Source-variable adjoint derivative for the rough curvature correction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:vh_mod_2_32
KIND: display
SOURCE: Yang-Mills_Global.tex#e:vh_mod_2_32@L12655-L12655
DISPOSITION: NODE le:curl_square_expectation#source-derivative
REASON: Source-variable adjoint derivative for the rough curvature correction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:section:refined_decay_mechanism
KIND: heading
SOURCE: Yang-Mills_Global.tex#section:refined_decay_mechanism@L12670-L12670
DISPOSITION: EXCLUDED
REASON: Section heading. The numbered results and substantive proof steps have individual entries.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:pr:decay_mechanism_expectation
KIND: proposition
SOURCE: Yang-Mills_Global.tex#pr:decay_mechanism_expectation@L12677-L12696
DISPOSITION: NODE pr:decay_mechanism_expectation
REASON: Negative expected decay quadratic form near Yang–Mills connections (Mehler computation).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decay_mechanism_YM_closedness_assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decay_mechanism_YM_closedness_assumption@L12682-L12682
DISPOSITION: NODE pr:decay_mechanism_expectation
REASON: Negative expected decay quadratic form near Yang–Mills connections (Mehler computation).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decay_mechanism_curvature_assumption
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decay_mechanism_curvature_assumption@L12687-L12687
DISPOSITION: NODE pr:decay_mechanism_expectation
REASON: Negative expected decay quadratic form near Yang–Mills connections (Mehler computation).
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decay_mechanism_expectation_mid0
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decay_mechanism_expectation_mid0@L12710-L12710
DISPOSITION: NODE pr:decay_mechanism_expectation#gaussian-localization
REASON: Covariance formula, spatial localization and transported-curvature error.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decay_mechanism_expectation_mid_commutator
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decay_mechanism_expectation_mid_commutator@L12713-L12713
DISPOSITION: NODE pr:decay_mechanism_expectation#gaussian-localization
REASON: Covariance formula, spatial localization and transported-curvature error.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decay_mechanism_commutator
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decay_mechanism_commutator@L12719-L12719
DISPOSITION: NODE pr:decay_mechanism_expectation#gaussian-localization
REASON: Covariance formula, spatial localization and transported-curvature error.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decay_mechanism_expectation_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decay_mechanism_expectation_mid@L12743-L12743
DISPOSITION: NODE pr:decay_mechanism_expectation#near-YM-replacement, pr:decay_mechanism_expectation#trace
REASON: The transported Mehler replacement and the following trace evaluation have different obligations.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:lambda_i_F_relation
KIND: display
SOURCE: Yang-Mills_Global.tex#e:lambda_i_F_relation@L12750-L12750
DISPOSITION: NODE pr:decay_mechanism_expectation#trace
REASON: Pointwise choice of the curvature-block eigenbasis in the trace.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decay_mechanism_expectation_mid_case1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decay_mechanism_expectation_mid_case1@L12766-L12766
DISPOSITION: NODE pr:decay_mechanism_expectation#positive-mode
REASON: +λ modes of the Mehler quadratic form give the negative main term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:exists_YM_close_interval
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:exists_YM_close_interval@L12808-L12828
DISPOSITION: EXCLUDED
REASON: The source uses the localized quantitative norm and integrated curvature parts. L12917 marks the pointwise lower bound as unnecessary for the proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:exists_YM_close_interval_a0
KIND: display
SOURCE: Yang-Mills_Global.tex#e:exists_YM_close_interval_a0@L12813-L12813
DISPOSITION: NODE le:exists_YM_close_interval#choose
REASON: Dissipative choice of t_min and of t₀, t_{1/2}, t₁ with the derivative and Y budgets.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:exists_YM_close_interval1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:exists_YM_close_interval1@L12818-L12818
DISPOSITION: NODE le:exists_YM_close_interval#choose
REASON: Dissipative choice of t_min and of t₀, t_{1/2}, t₁ with the derivative and Y budgets.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:exists_YM_close_interval2
KIND: display
SOURCE: Yang-Mills_Global.tex#e:exists_YM_close_interval2@L12820-L12820
DISPOSITION: NODE le:exists_YM_close_interval#choose
REASON: Dissipative choice of t_min and of t₀, t_{1/2}, t₁ with the derivative and Y budgets.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:YM_close_interval_pointwise_lower_bound
KIND: display
SOURCE: Yang-Mills_Global.tex#e:YM_close_interval_pointwise_lower_bound@L12825-L12825
DISPOSITION: EXCLUDED
REASON: The source uses the localized quantitative norm and integrated curvature parts. L12917 marks the pointwise lower bound as unnecessary for the proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:remark-curvature-pointwise-in-time-bound-Fnorm
KIND: display
SOURCE: Yang-Mills_Global.tex#e:remark-curvature-pointwise-in-time-bound-Fnorm@L12836-L12836
DISPOSITION: NODE le:exists_YM_close_interval#choose
REASON: The pointwise curvature envelope supplies the cap used in constructing the short interval.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:exists_YM_close_interval_mid
KIND: display
SOURCE: Yang-Mills_Global.tex#e:exists_YM_close_interval_mid@L12843-L12843
DISPOSITION: NODE le:exists_YM_close_interval#choose
REASON: Dissipative choice of t_min and of t₀, t_{1/2}, t₁ with the derivative and Y budgets.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:covd_B_F_B_evolution
KIND: display
SOURCE: Yang-Mills_Global.tex#e:covd_B_F_B_evolution@L12856-L12856
DISPOSITION: NODE le:exists_YM_close_interval#choose
REASON: Dissipative choice of t_min and of t₀, t_{1/2}, t₁ with the derivative and Y budgets.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:F_B_YM_fluctuation
KIND: display
SOURCE: Yang-Mills_Global.tex#e:F_B_YM_fluctuation@L12881-L12881
DISPOSITION: EXCLUDED
REASON: The source uses the localized quantitative norm and integrated curvature parts. L12917 marks the pointwise lower bound as unnecessary for the proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:F_B_YM_fluctuation_mid1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:F_B_YM_fluctuation_mid1@L12889-L12889
DISPOSITION: EXCLUDED
REASON: The source uses the localized quantitative norm and integrated curvature parts. L12917 marks the pointwise lower bound as unnecessary for the proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:decrease_expectataion_mono
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:decrease_expectataion_mono@L12921-L12932
DISPOSITION: NODE le:decrease_expectataion_mono
REASON: Monotonicity of the expected Hessian quadratic form up to T^{−1/2−2κ}.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:cor:decrease_expectataion_mono
KIND: corollary
SOURCE: Yang-Mills_Global.tex#cor:decrease_expectataion_mono@L12971-L12985
DISPOSITION: NODE cor:decrease_expectataion_mono
REASON: Comparison of the full-horizon decay form with a local window ending at t₁.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:decrease_expectataion_mono
KIND: display
SOURCE: Yang-Mills_Global.tex#e:decrease_expectataion_mono@L12976-L12976
DISPOSITION: NODE cor:decrease_expectataion_mono
REASON: Comparison of the full-horizon decay form with a local window ending at t₁.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:semisimple_part
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:semisimple_part@L13030-L13043
DISPOSITION: NODE le:semisimple_part
REASON: The semisimple curvature part carries the lower bound, in L² and on the selected interval in L¹.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:semisimple_part
KIND: display
SOURCE: Yang-Mills_Global.tex#e:semisimple_part@L13035-L13035
DISPOSITION: NODE le:semisimple_part
REASON: The semisimple curvature part carries the lower bound, in L² and on the selected interval in L¹.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:semisimple_part_L1
KIND: display
SOURCE: Yang-Mills_Global.tex#e:semisimple_part_L1@L13040-L13040
DISPOSITION: NODE le:semisimple_part#L1
REASON: L¹ lower bound via Gagliardo–Nirenberg and the selected derivative bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:centre_part
KIND: display
SOURCE: Yang-Mills_Global.tex#e:centre_part@L13048-L13048
DISPOSITION: NODE le:semisimple_part#central
REASON: Central curvature decays and cannot carry the lower bound.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:lollipop_difference
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:lollipop_difference@L13101-L13111
DISPOSITION: NODE le:lollipop_difference
REASON: Gauge-aligned difference of smoothed linear objects for two backgrounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:sec:improved_stochastic_estimates_fluctuations
KIND: heading
SOURCE: Yang-Mills_Global.tex#sec:improved_stochastic_estimates_fluctuations@L13134-L13134
DISPOSITION: EXCLUDED
REASON: Section heading. The numbered results and substantive proof steps have individual entries.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:cross_term_expansion
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:cross_term_expansion@L13136-L13144
DISPOSITION: NODE le:cross_term_expansion
REASON: First-chaos moments of the curvature/derivative cross term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:cross_term_expansion
KIND: display
SOURCE: Yang-Mills_Global.tex#e:cross_term_expansion@L13140-L13140
DISPOSITION: NODE le:cross_term_expansion
REASON: First-chaos moments of the curvature/derivative cross term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:phi_cross_term_estimate
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:phi_cross_term_estimate@L13159-L13167
DISPOSITION: NODE le:phi_cross_term_estimate
REASON: First-chaos moments of the Higgs cubic cross term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:phi_cross_term_expectation
KIND: display
SOURCE: Yang-Mills_Global.tex#e:phi_cross_term_expectation@L13164-L13164
DISPOSITION: NODE le:phi_cross_term_estimate
REASON: First-chaos moments of the Higgs cubic cross term.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:decay_mechanism_fluctuations
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:decay_mechanism_fluctuations@L13185-L13192
DISPOSITION: NODE le:decay_mechanism_fluctuations
REASON: Centered second-chaos moments of the bracket pairing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:e:boundIntegral
KIND: display
SOURCE: Yang-Mills_Global.tex#e:boundIntegral@L13219-L13222
DISPOSITION: NODE e:boundIntegral
REASON: Custom equation label. The time integral is used here and again at L13260.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:curl_square_fluctuations
KIND: lemma
SOURCE: Yang-Mills_Global.tex#le:curl_square_fluctuations@L13227-L13234
DISPOSITION: NODE le:curl_square_fluctuations
REASON: Centered second-chaos moments of the squared directional derivative.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:uh_bound#smoothing
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:uh_bound#smoothing@L12543-L12547
DISPOSITION: NODE le:uh_bound#smoothing
REASON: L^p smoothing of the unit-forced solution.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f


ITEM: inv:le:uh_bound#weighted-energy
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:uh_bound#weighted-energy@L12548-L12564
DISPOSITION: NODE le:uh_bound#weighted-energy
REASON: Weighted differential inequality and passage through the initial endpoint.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:section10-freeze
REVIEWER: claude-opus:4d962c74-bf7b-4e68-8c1f-27ed9166a498

ITEM: inv:e:uh_derivative_estimate2#proof
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#e:uh_derivative_estimate2@L12565-L12565
DISPOSITION: NODE e:uh_derivative_estimate2
REASON: Specialization of the preceding weighted estimate and time Hölder.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:section10-freeze
REVIEWER: claude-opus:4d962c74-bf7b-4e68-8c1f-27ed9166a498

ITEM: inv:ext:time-holder
KIND: external
SOURCE: external:standard#holder-integral
DISPOSITION: NODE ext:time-holder
REASON: Hölder on the time interval in the specialization at L12565.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:section10-freeze
REVIEWER: claude-opus:4d962c74-bf7b-4e68-8c1f-27ed9166a498
ITEM: inv:pr:decay_mechanism_expectation#negative-mode
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:decay_mechanism_expectation#negative-mode@L12790-L12800
DISPOSITION: NODE pr:decay_mechanism_expectation#negative-mode
REASON: −λ modes are bounded on the (log|log T|)²/T scale.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:pr:decay_mechanism_expectation#kernel-mode
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#pr:decay_mechanism_expectation#kernel-mode@L12802-L12803
DISPOSITION: NODE pr:decay_mechanism_expectation#kernel-mode
REASON: Kernel modes of the curvature block contribute zero.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:exists_YM_close_interval#loss-at-unsampled-time
KIND: claim
SOURCE: Yang-Mills_Global.tex#le:exists_YM_close_interval#loss-at-unsampled-time@L12913-L12915
DISPOSITION: EXCLUDED
REASON: The source uses the localized quantitative norm and integrated curvature parts. L12917 marks the pointwise lower bound as unnecessary for the proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:exists_YM_close_interval#optional-pointwise-bound
KIND: claim
SOURCE: Yang-Mills_Global.tex#le:exists_YM_close_interval#optional-pointwise-bound@L12916-L12918
DISPOSITION: EXCLUDED
REASON: The source uses the localized quantitative norm and integrated curvature parts. L12917 marks the pointwise lower bound as unnecessary for the proof.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:decrease_expectataion_mono#hessian-derivative
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:decrease_expectataion_mono#hessian-derivative@L12935-L12960
DISPOSITION: NODE le:decrease_expectataion_mono#hessian-derivative
REASON: Pathwise time derivative of ⟨v,Hv⟩ and the integrated comparison.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:decrease_expectataion_mono#error-integral
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:decrease_expectataion_mono#error-integral@L12961-L12966
DISPOSITION: NODE le:decrease_expectataion_mono#error-integral
REASON: Expected Hessian error integral on [t₁,T].
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:cor:decrease_expectataion_mono#independent-windows
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#cor:decrease_expectataion_mono#independent-windows@L12987-L13006
DISPOSITION: NODE cor:decrease_expectataion_mono#independent-windows
REASON: Independent noise windows; outer windows by the smooth curl estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:cor:decrease_expectataion_mono#shifted-monotonicity
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#cor:decrease_expectataion_mono#shifted-monotonicity@L13008-L13017
DISPOSITION: NODE cor:decrease_expectataion_mono#shifted-monotonicity
REASON: Middle window: Hessian form and shifted monotonicity lemma.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:cor:decrease_expectataion_mono#endpoint
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#cor:decrease_expectataion_mono#endpoint@L13019-L13024
DISPOSITION: NODE cor:decrease_expectataion_mono#endpoint
REASON: Endpoint conversion at t₁ with error C(t₁−t_{1/2})⁻¹.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:main:prop-YM-connection-decay-mechanism#local-mehler
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:prop-YM-connection-decay-mechanism#local-mehler@L13072-L13083
DISPOSITION: NODE main:prop-YM-connection-decay-mechanism#local-mehler
REASON: Shifted application of the Mehler proposition on [t₀,t₁].
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:main:prop-YM-connection-decay-mechanism#short-window-hessian
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:prop-YM-connection-decay-mechanism#short-window-hessian@L13079-L13083
DISPOSITION: NODE main:prop-YM-connection-decay-mechanism#short-window-hessian
REASON: Source gap at L13079: full-horizon comparison for the selected short window.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:main:prop-YM-connection-decay-mechanism#normalized-jensen
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#main:prop-YM-connection-decay-mechanism#normalized-jensen@L13085-L13094
DISPOSITION: NODE main:prop-YM-connection-decay-mechanism#normalized-jensen
REASON: Normalized Jensen lower bound for the Mehler integral and final assembly.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:lollipop_difference#shifted-comparison
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:lollipop_difference#shifted-comparison@L13119-L13128
DISPOSITION: NODE le:lollipop_difference#shifted-comparison
REASON: Shifted curvature one-form comparison with mollified delta data.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:cross_term_expansion#first-chaos
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:cross_term_expansion#first-chaos@L13146-L13156
DISPOSITION: NODE le:cross_term_expansion#first-chaos
REASON: Connection first chaos: integration by parts onto the curvature and Gaussian covariance.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:phi_cross_term_estimate#first-chaos
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:phi_cross_term_estimate#first-chaos@L13170-L13181
DISPOSITION: NODE le:phi_cross_term_estimate#first-chaos
REASON: Higgs first chaos: scalar diamagnetic domination tested against |H|²H.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:le:curl_square_fluctuations#centered-curl
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#le:itobjects1_fluctuations@L15187-L15194
DISPOSITION: NODE le:curl_square_fluctuations#centered-curl
REASON: The centered curl obligation at this consumer is the same at L15288.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:jensen-inequality
KIND: external
SOURCE: external:standard#jensen-inequality
DISPOSITION: NODE ext:jensen-inequality
REASON: Jensen's inequality for a convex function and a probability measure.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:external:Kir08#thm-6.10-6.24
KIND: external
SOURCE: external:Kir08#thm-6.10-6.24
DISPOSITION: NODE external:Kir08#thm-6.10-6.24
REASON: Compact Lie algebra is the direct sum of its centre and a semisimple ideal.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:torus-mean-zero-heat-decay
KIND: external
SOURCE: external:standard#torus-mean-zero-heat-decay
DISPOSITION: NODE ext:torus-mean-zero-heat-decay
REASON: Exponential L² decay of the mean-zero scalar heat flow on the torus.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:ext:torus-nash-gn
KIND: external
SOURCE: external:standard#torus-nash-gn
DISPOSITION: NODE ext:torus-nash-gn
REASON: L¹–L² Gagliardo–Nirenberg (Nash) inequality on the two-torus.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex:/root/stochastic-coverage-67
REVIEWER: claude-opus:8e368be4-9392-4377-bd8a-b1b1b1b2d86f

ITEM: inv:prelim:prop-X-supermartingale
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prelim:prop-X-supermartingale@L3630-L3654
DISPOSITION: NODE prelim:prop-X-supermartingale
REASON: Conditional moments of the two-step perturbed recursion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-recursive-rewritten
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-recursive-rewritten@L3790-L3796
DISPOSITION: NODE prelim:eq-recursive-rewritten
REASON: Nonnegative clipped drift in the recursive inequality.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-corrected-process
KIND: definition
SOURCE: Yang-Mills_Global.tex#prelim:eq-corrected-process@L3797-L3801
DISPOSITION: NODE prelim:eq-corrected-process
REASON: Real adapted process from the conditional fluctuation correction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-X-supermartingale#tower-W
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-X-supermartingale#tower-W@L3806-L3811
DISPOSITION: NODE prelim:prop-X-supermartingale#tower-W
REASON: Consume the two-step fluctuation lag by the tower property.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-X-supermartingale#minkowski
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-X-supermartingale#minkowski@L3812-L3821
DISPOSITION: NODE prelim:prop-X-supermartingale#minkowski
REASON: Conditional Minkowski with the drift and the correction.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-X-supermartingale#decay-comparison
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-X-supermartingale#decay-comparison@L3821-L3825
DISPOSITION: NODE prelim:prop-X-supermartingale#decay-comparison
REASON: Corrected drift controls the decay of Z.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-Z-reduction-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-Z-reduction-estimate@L3802-L3805
DISPOSITION: NODE prelim:eq-Z-reduction-estimate
REASON: Conditional Z recursion with the required logarithmic decay.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-X-supermartingale#apply-Z-lemma
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-X-supermartingale#apply-Z-lemma@L3825-L3829
DISPOSITION: NODE prelim:prop-X-supermartingale#apply-Z-lemma
REASON: Use the frozen Z lemma at a fixed admissible exponent.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-X-supermartingale#conclusion
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-X-supermartingale#conclusion@L3830-L3836
DISPOSITION: NODE prelim:prop-X-supermartingale#conclusion
REASON: Transfer the two bounds at the initial data and observation index.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time
KIND: proposition
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time@L3843-L3857
DISPOSITION: NODE prelim:prop-stopping-time
REASON: Conditional moments at the successor of the physical-time crossing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-supermartingales
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-supermartingales@L3864-L3874
DISPOSITION: NODE prelim:eq-ST-supermartingales
REASON: Two excursion supermartingales for each shifted starting index.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time#shifted-stopping-time
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time#shifted-stopping-time@L3874-L3874
DISPOSITION: NODE prelim:prop-stopping-time#shifted-stopping-time
REASON: Shift the observation stopping index to the base filtration.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time#conditional-optional-stopping
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time#conditional-optional-stopping@L3874-L3882
DISPOSITION: NODE prelim:prop-stopping-time#conditional-optional-stopping
REASON: Conditional optional stopping for nonnegative generalized supermartingales.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-supermartingale-bound-1
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-supermartingale-bound-1@L3875-L3878
DISPOSITION: NODE prelim:eq-ST-supermartingale-bound-1
REASON: Random-horizon weighted supermartingale estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-supermartingale-bound-1prime
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-supermartingale-bound-1prime@L3879-L3882
DISPOSITION: NODE prelim:eq-ST-supermartingale-bound-1prime
REASON: Random-horizon r-power supermartingale estimate.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-supermartingale-bound-2
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-supermartingale-bound-2@L3883-L3885
DISPOSITION: NODE prelim:eq-ST-supermartingale-bound-2
REASON: Unweighted bound on an excursion through the random horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-supermartingale-bound-3
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-supermartingale-bound-3@L3883-L3887
DISPOSITION: NODE prelim:eq-ST-supermartingale-bound-3
REASON: Polynomially weighted bound on an excursion through the random horizon.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time#nu-finite
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time#nu-finite@L3888-L3892
DISPOSITION: NODE prelim:prop-stopping-time#nu-finite
REASON: Almost-sure finiteness of every return to the small region.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-returns-below-R
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-returns-below-R@L3892-L3895
DISPOSITION: NODE prelim:eq-ST-returns-below-R
REASON: Infinitely many visits at indices with Z at most R.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-physical-times
KIND: definition
SOURCE: Yang-Mills_Global.tex#prelim:eq-physical-times@L3897-L3902
DISPOSITION: NODE prelim:eq-physical-times
REASON: Adapted physical times built from the positive increments.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time#small-region-moment
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time#small-region-moment@L3903-L3911
DISPOSITION: NODE prelim:prop-stopping-time#small-region-moment
REASON: Conditional inverse moment two increments past a small visit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-taukp1-lower-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-taukp1-lower-bound@L3912-L3917
DISPOSITION: NODE prelim:eq-taukp1-lower-bound
REASON: Conditional probability of a sufficiently long second future increment.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-visits
KIND: definition
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-visits@L3918-L3922
DISPOSITION: NODE prelim:eq-ST-visits
REASON: Count small-region visits in a bounded physical-time interval.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-visits-bound
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-visits-bound@L3922-L3932
DISPOSITION: NODE prelim:eq-ST-visits-bound
REASON: Conditional visit-count bound via disjoint packed time intervals.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time#t-diverges
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time#t-diverges@L3933-L3933
DISPOSITION: NODE prelim:prop-stopping-time#t-diverges
REASON: Accumulated physical times tend to infinity almost surely.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time#MT-properties
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time#MT-properties@L3935-L3942
DISPOSITION: NODE prelim:prop-stopping-time#MT-properties
REASON: First threshold crossing as a finite stopping time.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-one-excursion
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-one-excursion@L3944-L3955
DISPOSITION: NODE prelim:eq-ST-one-excursion
REASON: Bound the observation moment on the initial excursion.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-later-excursion
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-later-excursion@L3955-L3968
DISPOSITION: NODE prelim:eq-ST-later-excursion
REASON: Bound excursions started after a last small visit.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-decomposition
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-decomposition@L3970-L3980
DISPOSITION: NODE prelim:eq-ST-decomposition
REASON: Partition the crossing moment by the last visit to the small region.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-second-summand-p1
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-second-summand-p1@L3981-L3988
DISPOSITION: NODE prelim:eq-ST-second-summand-p1
REASON: Group the last-visit contributions into unit time intervals.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-ST-second-summand-p2
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-ST-second-summand-p2@L3989-L3998
DISPOSITION: NODE prelim:eq-ST-second-summand-p2
REASON: Sum the bounded visit counts against a summable time weight.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time#Z-at-MT
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time#Z-at-MT@L3999-L4003
DISPOSITION: NODE prelim:prop-stopping-time#Z-at-MT
REASON: Combine the three crossing contributions.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time#shift-to-MT-plus-1
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time#shift-to-MT-plus-1@L4003-L4010
DISPOSITION: NODE prelim:prop-stopping-time#shift-to-MT-plus-1
REASON: Bound the conditional moment one step after the crossing.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:prop-stopping-time#conclusion
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time#conclusion@L4011-L4015
DISPOSITION: NODE prelim:prop-stopping-time#conclusion
REASON: Transfer the corrected moment envelope to the successor observation of X.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:ext:cond-exp-tsum
KIND: external
SOURCE: external:standard#cond-exp-tsum
DISPOSITION: NODE ext:cond-exp-tsum
REASON: Conditional Tonelli for nonnegative countable sums.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:ext:cond-exp-integral
KIND: external
SOURCE: external:standard#cond-exp-integral
DISPOSITION: NODE ext:cond-exp-integral
REASON: Total integral of a generalized conditional expectation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-recursive
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-recursive@L3634-L3636
DISPOSITION: NODE prelim:prop-X-supermartingale
REASON: Premise or conclusion stated inside the proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-decay
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-decay@L3638-L3640
DISPOSITION: NODE prelim:prop-X-supermartingale
REASON: Premise or conclusion stated inside the proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-fluctuation
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-fluctuation@L3642-L3644
DISPOSITION: NODE prelim:prop-X-supermartingale
REASON: Premise or conclusion stated inside the proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-fluctuation-initial
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-fluctuation-initial@L3646-L3648
DISPOSITION: NODE prelim:prop-X-supermartingale
REASON: Premise or conclusion stated inside the proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-X-conclusion
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-X-conclusion@L3651-L3653
DISPOSITION: NODE prelim:prop-X-supermartingale
REASON: Premise or conclusion stated inside the proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-time-increment-moments
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-time-increment-moments@L3845-L3847
DISPOSITION: NODE prelim:prop-stopping-time
REASON: Premise or conclusion stated inside the proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:prelim:eq-stopping-time-final-estimate
KIND: display
SOURCE: Yang-Mills_Global.tex#prelim:eq-stopping-time-final-estimate@L3853-L3855
DISPOSITION: NODE prelim:prop-stopping-time
REASON: Premise or conclusion stated inside the proposition.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:scope:section-3-5-transition
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#scope:section-3-5-transition@L3839-L3841
DISPOSITION: EXCLUDED
REASON: Forward reference to the actual §11 instantiation.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:ext:optional-stopping-nonneg-supermartingale
KIND: citation
SOURCE: Yang-Mills_Global.tex#prelim:prop-stopping-time@L3874-L3874
DISPOSITION: NODE ext:optional-stopping-nonneg-supermartingale
REASON: Record the printed optional stopping citation used at both random-horizon bounds.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review

ITEM: inv:scope:section-3-5-technical-remarks
KIND: proof-region
SOURCE: Yang-Mills_Global.tex#scope:section-3-5-technical-remarks@L3859-L3862
DISPOSITION: EXCLUDED
REASON: Terminology and exposition after the statement. The two substantive obligations appear separately in the proof records.
COVERAGE_STATUS: REVIEWED
EXTRACTOR: codex-orchestrator/phase3-section-3-5
REVIEWER: codex:/root/root_stopping_review
