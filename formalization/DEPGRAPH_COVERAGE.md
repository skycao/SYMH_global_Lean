# Proof-source coverage manifest — Yang-Mills_Global.tex (pilot)

CORPUS: Yang-Mills_Global.tex @ git 54eeb35, sha256 ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c (pilot scope: root closures of lemma:gronwall, L3551-3565, and prelim:lem-Z-supermartingale-bound, L3668-3787)

Every theorem-like source unit, definition, reused display, citation, and
candidate substantive proof paragraph in scope receives exactly one disposition.
The rest of the paper is out of scope for this graph version and will be
inventoried when its anchors are frozen.
SCOPE: only the root closures of lemma:gronwall (L3551-L3565) and
prelim:lem-Z-supermartingale-bound (L3668-L3787); this is not a whole-paper inventory.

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
