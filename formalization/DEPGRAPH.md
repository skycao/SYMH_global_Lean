# Proof dependency database — Yang-Mills_Global.tex (pilot roots)

GRAPH_VERSION: 4
ROOTS: lemma:gronwall, prelim:lem-Z-supermartingale-bound
CORPUS: Yang-Mills_Global.tex @ git 54eeb35, sha256 ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c (pilot scope: root closures of lemma:gronwall, L3551-3565, and prelim:lem-Z-supermartingale-bound, L3668-3787)
CONVENTIONS: Lebesgue measure on [0,t]; L^inf = essential supremum (interpretive; source gives no definition); norms [0,inf]-valued; "uniformly over t in [0,T]" = for every t in [0,T] (no constant); functions nonnegative on [0,T]; E[X|G] for X >= 0 is the generalized [0,inf]-valued conditional expectation, no integrability (author ruling R-001); inequalities between conditional expectations hold almost surely; 'supermartingale' = adapted, with E[X_{m+1} given G_m] <= X_m a.s. in the generalized sense, no integrability (R-001); the bounded-Z_0 reduction of the Remark at L3656-3658 is not modelled; 'on {E}' = a.s. on the event E; inf of the empty set = +inf; in Section 3.5, K is a real constant >= 1 (not the dyadic K of the notation section, L2532), alpha and beta are real parameters (not space-time indices, L2536), nu is a stopping time; log is the natural logarithm
STANDING_ASSUMPTIONS: -
EXTERNAL_POLICY: results cited by the source are KIND external with external:<bib-key>#<result>; standard measure-theoretic/probabilistic theorems the source invokes by name or uses implicitly without citation (e.g. conditional Jensen, tower property, monotonicity/additivity of conditional expectation, hitting times are stopping times) are KIND external with external:standard#<fact> and NOTE 'uncited standard fact', stated in the CONVENTIONS form (R-001) with any departure from the textbook form noted; elementary deterministic real-analysis facts stay inside the consuming node or a step node; unproved uncited bridges specific to the paper (including a lemma of the paper stated without proof) are step/application nodes with SOURCE_GAP
FROZEN_ANCHORS: lemma:gronwall, prelim:lem-Z-supermartingale-bound
FROZEN_MANIFEST: mathlib_project/frozen-anchors.json | sha256:9356b43ff02ff705a5a1d56e12762a310828721b8f400e163e16e9905ebb6847
WRITER: orchestrator/session-1 (Opus 5.5 main session)
GLOBAL_REVIEWER: global-review/opus-4
GLOBAL_REVIEW_REF: formalization/audits/2026-11-11-topology-global-Z.md

The dependency direction is `NODE -> prerequisite`. `DEPS` is conjunctive.
`ROUTES` lists alternative `KIND: route` nodes; one route is sufficient.
Lean fields are initialized planning metadata and are not evaluated here.
This graph records source topology only; Lean proof status lives in
`formalization/PROGRESS.md`.

SCOPE: This graph covers ONLY the root closures of lemma:gronwall (L3551-L3565)
and prelim:lem-Z-supermartingale-bound (L3668-L3787). It is not a whole-paper
graph: consumers of these roots (e.g. the Gronwall-loss notation at L4059-4066,
applications at L4256 and L4631; Propositions prelim:prop-X-supermartingale and
prelim:prop-stopping-time, which use the Z-lemma and its proof internals) and all
other results of Yang-Mills_Global.tex are uninventoried in this version.

## Nodes

NODE: lemma:gronwall
KIND: lemma
TITLE: Gronwall inequality in L^inf/L^1 form on [0,T]
STATEMENT_SOURCE: Yang-Mills_Global.tex#lemma:gronwall@L3551-L3561
PROOF_SOURCE: Yang-Mills_Global.tex#lemma:gronwall@L3551-L3561
CONTRACT_ID: lemma:gronwall
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f, a, b : [0,T] -> [0,inf); a in L^1([0,T]); f, b in L^inf([0,T]); for every t in [0,T], ||f||_{L^inf([0,t])} <= ||a f||_{L^1([0,t])} + ||b||_{L^inf([0,t])}
SOURCE_QUANTIFIERS: for all T (real; not introduced in the statement), f, a, b satisfying the hypotheses; for all t in [0,T]
SOURCE_CONCLUSION: ||f||_{L^inf([0,t])} <= ||b||_{L^inf([0,t])} * exp ||a||_{L^1([0,t])}
CONSTANT_SCOPE: none (sharp: constant 1)
FROZEN_FILE: YangMillsGlobal/Frozen/Prelim/Gronwall.lean
FROZEN_DECL: YangMillsGlobal.gronwall
FROZEN_ANCHOR_ID: gronwall_v1
FROZEN_ABI_SHA256: ad70d84574fd87f31b54815c45e6172b68d2330fcd2f440d5327dbbda9d65366
DEPS: lemma:gronwall#omitted-proof
ROUTES: -
ROUTE_FOR: -
EDGE: lemma:gronwall#omitted-proof | Yang-Mills_Global.tex#lemma:gronwall@L3551-L3561 | the lemma is asserted (titled "[Gronwall]") with no proof environment and no citation; its truth rests entirely on the omitted argument
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-1 (audits/2026-11-10-topology-slice-gronwall.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: source gives statement only; see omitted-proof step

NODE: lemma:gronwall#omitted-proof
KIND: step
TITLE: Omitted proof of the L^inf/L^1 Gronwall inequality
STATEMENT_SOURCE: Yang-Mills_Global.tex#lemma:gronwall@L3551-L3561
PROOF_SOURCE: Yang-Mills_Global.tex#lemma:gronwall@L3551-L3551
CONTRACT_ID: lemma:gronwall#omitted-proof
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: f, a, b : [0,T] -> [0,inf); a in L^1([0,T]); f, b in L^inf([0,T]); for every t in [0,T], ||f||_{L^inf([0,t])} <= ||a f||_{L^1([0,t])} + ||b||_{L^inf([0,t])}
SOURCE_QUANTIFIERS: for all T (real; not introduced in the statement), f, a, b satisfying the hypotheses; for all t in [0,T]
SOURCE_CONCLUSION: ||f||_{L^inf([0,t])} <= ||b||_{L^inf([0,t])} * exp ||a||_{L^1([0,t])}
CONSTANT_SCOPE: none (sharp: constant 1)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-1 (audits/2026-11-10-topology-slice-gronwall.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source states lemma:gronwall (titled "[Gronwall]") with no proof environment, no preceding justification, and no citation (no Gronwall/Bellman entry in Library.bib or the .bbl). No ingredients are named; any proof is supplied by the formalization. Unlike proofs the paper deliberately omits (marked with \qedsymbol, e.g. L3590), this lemma carries no such marker.

NODE: prelim:lem-Z-supermartingale-bound
KIND: lemma
TITLE: Moment bound for a process with supermartingale-type p-th moment decay
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3668-L3678
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3680-L3787
CONTRACT_ID: prelim:lem-Z-supermartingale-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: filtration (G_m)_{m>=0} on a probability space; (Z_m)_{m>=0} adapted, Z_m >= 10 for all m almost surely; c > 0, K >= 1, p > 3/2; for all m >= 0: E[Z_{m+1}^p | G_m]^{1/p} <= Z_m - c sqrt(Z_m)/log(Z_m) + K (prelim:eq-Z-assumption)
SOURCE_QUANTIFIERS: for all c, K, p (as above); for all r, alpha with 0 < r < p - 1/2 and 1/2 < alpha < min(p - r, 1); there exists C; for every filtration and process satisfying the hypotheses; for all m >= 0
SOURCE_CONCLUSION: E[Z_m^r | G_0] <= min(Z_0^r, C Z_0^p / (m+1)^{(p-r)/alpha}) + C almost surely (prelim:eq-Z-conclusion)
CONSTANT_SCOPE: C = C(alpha, c, p, r, K): depends only on alpha, c, p, r, K; precedes the probability space, filtration, process and m
FROZEN_FILE: YangMillsGlobal/Frozen/Prelim/SupermartingaleZ.lean
FROZEN_DECL: YangMillsGlobal.supermartingale_Z_bound
FROZEN_ANCHOR_ID: supermartingale_Z_bound_v1
FROZEN_ABI_SHA256: 8ee781504f29e39be7d7b511c0322a437d45e1ee6d3392087bf218b1fdd997e3
DEPS: prelim:lem-Z-supermartingale-bound#step5-conclusion, prelim:lem-Z-supermartingale-bound#step1-asymptotics, prelim:eq-single-excursion
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:lem-Z-supermartingale-bound#step5-conclusion | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3777-L3786 | Step 5 derives the conclusion prelim:eq-Z-conclusion
EDGE: prelim:lem-Z-supermartingale-bound#step1-asymptotics | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3786-L3786 | the closing step consumes the constant scopes R(alpha,c,p,K), A(alpha,c,p,K,R) to get C = C(alpha,c,p,r,K)
EDGE: prelim:eq-single-excursion | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3786-L3786 | the closing step consumes the constant scope B(alpha,p,r,A) to get C = C(alpha,c,p,r,K)
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: frozen root; the five proof steps are modelled below

NODE: prelim:lem-Z-supermartingale-bound#step1-asymptotics
KIND: step
TITLE: Choice of R and A: deterministic bounds on the recursion map
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3683-L3684
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3683-L3684
CONTRACT_ID: prelim:lem-Z-supermartingale-bound#step1-asymptotics
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: c > 0, K >= 1, p > 3/2, 1/2 < alpha < 1
SOURCE_QUANTIFIERS: there exist R = R(alpha,c,p,K) and then A = A(alpha,c,p,K,R); for all z >= 10
SOURCE_CONCLUSION: if z > R then (z - c sqrt(z)/log z + K)^p <= z^p - z^{p-alpha}; if z <= R then (z - c sqrt(z)/log z + K)_+^p <= A^p
CONSTANT_SCOPE: R depends only on alpha, c, p, K; A only on alpha, c, p, K, R
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: SOURCE_GAP: the source asserts these consequences of prelim:eq-Z-assumption ('After choosing R sufficiently large, and then choosing A sufficiently large') without the computation; the large-z bound needs alpha > 1/2. Extracted as the deterministic content of Step 1.

NODE: prelim:eq-Z-bound-large-values
KIND: display
TITLE: Step 1: conditional p-th moment drops by Z_m^{p-alpha} above R
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:eq-Z-bound-large-values@L3685-L3686
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3683-L3689
CONTRACT_ID: prelim:eq-Z-bound-large-values
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z adapted to (G_m), Z_m >= 10 for all m a.s.; c > 0, K >= 1, p > 3/2; for all m >= 0, E[Z_{m+1}^p | G_m]^{1/p} <= Z_m - c sqrt(Z_m)/log(Z_m) + K a.s. (prelim:eq-Z-assumption); R from Step 1; 1/2 < alpha < 1 (as in Step 1)
SOURCE_QUANTIFIERS: for R as in Step 1; for every probability space, filtration and process satisfying the hypotheses; for all m >= 0, almost surely on {Z_m > R}
SOURCE_CONCLUSION: E[Z_{m+1}^p | G_m] <= Z_m^p - Z_m^{p-alpha}
CONSTANT_SCOPE: R as in Step 1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prelim:lem-Z-supermartingale-bound#step1-asymptotics
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:lem-Z-supermartingale-bound#step1-asymptotics | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3683-L3686 | the assumption raised to the p-th power is bounded using the large-z deterministic bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: follows from the lemma's hypothesis prelim:eq-Z-assumption (a premise, not a node) and Step 1

NODE: prelim:eq-Z-bound-small-values
KIND: display
TITLE: Step 1: conditional p-th moment bounded by A^p at or below R
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:eq-Z-bound-small-values@L3687-L3688
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3683-L3689
CONTRACT_ID: prelim:eq-Z-bound-small-values
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z adapted to (G_m), Z_m >= 10 for all m a.s.; c > 0, K >= 1, p > 3/2; for all m >= 0, E[Z_{m+1}^p | G_m]^{1/p} <= Z_m - c sqrt(Z_m)/log(Z_m) + K a.s. (prelim:eq-Z-assumption); R, A from Step 1; 1/2 < alpha < 1 (as in Step 1)
SOURCE_QUANTIFIERS: for R, A as in Step 1; for every probability space, filtration and process satisfying the hypotheses; for all m >= 0, almost surely on {Z_m <= R}
SOURCE_CONCLUSION: E[Z_{m+1}^p | G_m] <= A^p
CONSTANT_SCOPE: R, A as in Step 1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prelim:lem-Z-supermartingale-bound#step1-asymptotics
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:lem-Z-supermartingale-bound#step1-asymptotics | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3683-L3688 | the assumption raised to the p-th power is bounded using the small-z deterministic bound
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: follows from prelim:eq-Z-assumption (premise) and Step 1

NODE: prelim:lem-Z-supermartingale-bound#step2-H-properties
KIND: step
TITLE: H_m is strictly increasing and concave
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3691-L3695
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3695-L3695
CONTRACT_ID: prelim:lem-Z-supermartingale-bound#step2-H-properties
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < alpha < p; beta = alpha/p in (0,1); H_m(x) = (x^beta + beta m)^{1/beta} on [0,inf)
SOURCE_QUANTIFIERS: for all m >= 0
SOURCE_CONCLUSION: H_m is strictly increasing and concave on [0,inf)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: justified in the source by 'a direct computation of the first and second derivatives'

NODE: prelim:lem-Z-supermartingale-bound#step2-concavity-inequality
KIND: step
TITLE: One-step decrease of H along the large-value bound
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3715-L3721
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3715-L3721
CONTRACT_ID: prelim:lem-Z-supermartingale-bound#step2-concavity-inequality
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < alpha < p; beta = alpha/p in (0,1); H_m as in Step 2; z >= 1 (in the source z = Z_m on {Z_m > R}, Z_m >= 10)
SOURCE_QUANTIFIERS: for all m >= 0 and all z >= 1
SOURCE_CONCLUSION: (z^p - z^{p-alpha})^beta <= (z^p)^beta - beta, hence H_{m+1}(z^p - z^{p-alpha}) <= H_m(z^p)
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: concavity of x -> x^beta (tangent line at z^p, slope beta (z^p)^{beta-1}, with (z^p)^{beta-1} z^{p-alpha} = 1) and monotonicity of y -> y^{1/beta}; elementary, not an external

NODE: prelim:eq-supermartingale
KIND: display
TITLE: Stopped H-process is a supermartingale
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:eq-supermartingale@L3696-L3702
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3703-L3722
CONTRACT_ID: prelim:eq-supermartingale
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z adapted to (G_m), Z_m >= 10 for all m a.s.; c > 0, K >= 1, p > 3/2; prelim:eq-Z-assumption for all m; 0 < r < p - 1/2, 1/2 < alpha < min(p - r, 1); beta = alpha/p; H_m(x) = (x^beta + beta m)^{1/beta}; R from Step 1; nu = inf{n >= 0 : Z_n <= R} (inf of the empty set = +inf)
SOURCE_QUANTIFIERS: for R as in Step 1; for every probability space, filtration and process satisfying the hypotheses; for all m >= 0
SOURCE_CONCLUSION: E[H_{nu wedge (m+1)}(Z^p_{nu wedge (m+1)}) given G_m] <= H_{nu wedge m}(Z^p_{nu wedge m}) a.s.; with the stopped process adapted, it is a supermartingale in the generalized sense (R-001, no integrability)
CONSTANT_SCOPE: R as in Step 1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prelim:eq-Z-bound-large-values, prelim:lem-Z-supermartingale-bound#step2-H-properties, prelim:lem-Z-supermartingale-bound#step2-concavity-inequality, ext:conditional-jensen, ext:cond-exp-pull-out, ext:discrete-hitting-time, ext:cond-exp-add
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:eq-Z-bound-large-values | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3710-L3713 | second summand on {nu > m} bounded via the large-value bound
EDGE: prelim:lem-Z-supermartingale-bound#step2-H-properties | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3709-L3713 | Jensen is applied to the concave increasing H_{m+1}, and monotonicity of H_{m+1} transfers the bound
EDGE: prelim:lem-Z-supermartingale-bound#step2-concavity-inequality | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3719-L3722 | H_{m+1}(Z_m^p - Z_m^{p-alpha}) <= H_m(Z_m^p) closes the second summand
EDGE: ext:conditional-jensen | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3709-L3713 | 'Using Jensen's inequality': E[H_{m+1}(Z_{m+1}^p) given G_m] <= H_{m+1}(E[Z_{m+1}^p given G_m])
EDGE: ext:cond-exp-pull-out | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3704-L3712 | the split by the G_m-measurable indicators 1{nu <= m}, 1{nu > m} and 'clearly equal to' for the first summand
EDGE: ext:discrete-hitting-time | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3695-L3712 | nu is declared a stopping time; 1{nu<=m}, 1{nu>m}, H_{nu wedge m}(Z^p_{nu wedge m}) are G_m-measurable ('clearly equal to' at L3709, pull-out at L3712)
EDGE: ext:cond-exp-add | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3704-L3708 | split into the two indicator summands
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: includes the decomposition prelim:eq-supermartingale-first/-second (L3704-L3708)

NODE: prelim:eq-supermartingale-simpler
KIND: display
TITLE: Stopped r-th power process is a supermartingale
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:eq-supermartingale-simpler@L3723-L3726
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3727-L3737
CONTRACT_ID: prelim:eq-supermartingale-simpler
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z adapted to (G_m), Z_m >= 10 for all m a.s.; c > 0, K >= 1, p > 3/2; prelim:eq-Z-assumption for all m; 0 < r < p - 1/2, 1/2 < alpha < min(p - r, 1); beta = alpha/p; H_m(x) = (x^beta + beta m)^{1/beta}; R from Step 1; nu = inf{n >= 0 : Z_n <= R} (inf of the empty set = +inf)
SOURCE_QUANTIFIERS: for R as in Step 1; for every probability space, filtration and process satisfying the hypotheses; for all m >= 0
SOURCE_CONCLUSION: E[Z_{nu wedge (m+1)}^r | G_m] <= Z_{nu wedge m}^r a.s.
CONSTANT_SCOPE: R as in Step 1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prelim:eq-Z-bound-large-values, ext:conditional-holder, ext:cond-exp-pull-out, ext:discrete-hitting-time, ext:cond-exp-add
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:eq-Z-bound-large-values | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3733-L3736 | on {nu > m}: E[Z_{m+1}^r given G_m] <= (Z_m^p - Z_m^{p-alpha})^{r/p} <= Z_m^r
EDGE: ext:conditional-holder | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3733-L3735 | 'Using Hölder's inequality': E[Z_{m+1}^r given G_m] <= E[Z_{m+1}^p given G_m]^{r/p}
EDGE: ext:cond-exp-pull-out | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3727-L3733 | decomposition prelim:eq-supermartingale-simpler-decomposition by G_m-measurable indicators
EDGE: ext:discrete-hitting-time | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3727-L3735 | G_m-measurability of the indicators and of Z_{nu wedge m}^r
EDGE: ext:cond-exp-add | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3728-L3732 | decomposition into two summands
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: includes the decomposition prelim:eq-supermartingale-simpler-decomposition (L3728-L3732)

NODE: prelim:eq-supermartingale-application
KIND: display
TITLE: Iterated supermartingale bound for the H-process
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:eq-supermartingale-application@L3745-L3747
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3744-L3748
CONTRACT_ID: prelim:eq-supermartingale-application
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z adapted to (G_m), Z_m >= 10 for all m a.s.; c > 0, K >= 1, p > 3/2; prelim:eq-Z-assumption for all m; 0 < r < p - 1/2, 1/2 < alpha < min(p - r, 1); beta = alpha/p; H_m(x) = (x^beta + beta m)^{1/beta}; R from Step 1; nu = inf{n >= 0 : Z_n <= R} (inf of the empty set = +inf)
SOURCE_QUANTIFIERS: for R as in Step 1; for every probability space, filtration and process satisfying the hypotheses; for all m >= 0
SOURCE_CONCLUSION: E[H_{nu wedge m}(Z_{nu wedge m}^p) | G_0] <= H_0(Z_0^p) = Z_0^p a.s.
CONSTANT_SCOPE: R as in Step 1
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prelim:eq-supermartingale, ext:cond-exp-tower, ext:cond-exp-mono, ext:cond-exp-pull-out
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:eq-supermartingale | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3744-L3747 | 'using the supermartingale property'
EDGE: ext:cond-exp-tower | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3744-L3747 | iterating the one-step supermartingale inequality from m down to 0 uses the tower property
EDGE: ext:cond-exp-mono | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3744-L3747 | E[E[X_{j+1} given G_j] given G_0] <= E[X_j given G_0] at each iteration step
EDGE: ext:cond-exp-pull-out | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3746-L3748 | E[H_0(Z_0^p) given G_0] = H_0(Z_0^p) = Z_0^p
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prelim:lem-Z-supermartingale-bound#step3-H-lower-bound
KIND: step
TITLE: Lower bound H_m(z^p) >= z^r (alpha m/p)^{(p-r)/alpha}
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3752-L3755
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3752-L3755
CONTRACT_ID: prelim:lem-Z-supermartingale-bound#step3-H-lower-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < r < p; 0 < alpha; z >= 0
SOURCE_QUANTIFIERS: for all m >= 0 and z >= 0
SOURCE_CONCLUSION: H_m(z^p) >= z^r (alpha m / p)^{(p-r)/alpha}
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: deterministic; splits the exponent p/alpha = r/alpha + (p-r)/alpha

NODE: prelim:eq-single-excursion
KIND: display
TITLE: Step 3: bound for an excursion above R
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:eq-single-excursion@L3739-L3743
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3743-L3760
CONTRACT_ID: prelim:eq-single-excursion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z adapted to (G_m), Z_m >= 10 for all m a.s.; c > 0, K >= 1, p > 3/2; prelim:eq-Z-assumption for all m; 0 < r < p - 1/2, 1/2 < alpha < min(p - r, 1); beta = alpha/p; H_m(x) = (x^beta + beta m)^{1/beta}; R from Step 1; nu = inf{n >= 0 : Z_n <= R} (inf of the empty set = +inf)
SOURCE_QUANTIFIERS: for R, A as in Step 1 there is B = B(alpha,p,r,A) such that, for every filtration and adapted process satisfying the lemma's hypotheses, with nu its hitting time of (-inf,R]: for all m >= 0
SOURCE_CONCLUSION: E[1{nu > m} Z_m^r | G_0] <= min(Z_0^r, B Z_0^p / (m+1)^{(p-r)/alpha}) a.s.
CONSTANT_SCOPE: B = B(alpha, p, r, A), chosen before the probability space, filtration, process and m (the argument uses no A; B = max(1,(2p/alpha)^{(p-r)/alpha}) suffices)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prelim:eq-supermartingale-simpler, prelim:eq-supermartingale-application, prelim:lem-Z-supermartingale-bound#step3-H-lower-bound, ext:cond-exp-tower, ext:cond-exp-mono, ext:cond-exp-pull-out
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:eq-supermartingale-simpler | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3743-L3744 | the Z_0^r bound: supermartingale property of Z_{nu wedge m}^r and 1{nu>m}Z_m^r <= Z_{nu wedge m}^r
EDGE: prelim:eq-supermartingale-application | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3744-L3751 | the B Z_0^p bound starts from the iterated H-bound and its lower bound by 1{nu>m}H_m(Z_m^p)
EDGE: prelim:lem-Z-supermartingale-bound#step3-H-lower-bound | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3752-L3758 | H_m(Z_m^p) >= Z_m^r (alpha m/p)^{(p-r)/alpha} turns the H-bound into the Z_m^r bound
EDGE: ext:cond-exp-tower | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3743-L3744 | iterating the supermartingale property of Z_{nu wedge m}^r down to G_0
EDGE: ext:cond-exp-mono | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3743-L3758 | 1{nu>m}Z_m^r <= Z_{nu wedge m}^r; H_{nu wedge m}(.) >= 1{nu>m}H_m(.); H_m(Z_m^p) >= Z_m^r(alpha m/p)^{(p-r)/alpha}, each transferred through E[. given G_0]
EDGE: ext:cond-exp-pull-out | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3743-L3758 | m = 0 case (1{nu>0}Z_0^r is G_0-measurable); deterministic factor (alpha m/p)^{(p-r)/alpha} pulled out
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: m = 0 is trivial, using Z_0 >= 10 >= 1 so Z_0^r <= Z_0^p, with B >= 1; for m >= 1, (m+1)/m <= 2 handles m -> m+1 ('B sufficiently large', L3760); the statement must be generic in the process because Step 4 applies it to (Z_{k+1+n})_n and the proof of prelim:prop-stopping-time (L3870, L3883) reuses it

NODE: prelim:lem-Z-supermartingale-bound#step4-time-shifted-excursion
KIND: application
TITLE: Step 3 applied to the process restarted at time k+1
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3766-L3769
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3766-L3769
CONTRACT_ID: prelim:lem-Z-supermartingale-bound#step4-time-shifted-excursion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: as prelim:eq-single-excursion, applied to the shifted process (Z_{k+1+n})_n with filtration (G_{k+1+n})_n
SOURCE_QUANTIFIERS: for all 0 <= k < m
SOURCE_CONCLUSION: E[1{Z_m > R, ..., Z_{k+1} > R} Z_m^r | G_{k+1}] <= B Z_{k+1}^p / (m-k)^{(p-r)/alpha} a.s.
CONSTANT_SCOPE: B as in Step 3
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prelim:eq-single-excursion
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:eq-single-excursion | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3766-L3769 | 'the time-shifted version of prelim:eq-single-excursion'
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: requires Step 3 for an arbitrary process; the shifted process discharges all three premises: adaptedness to (G_{k+1+n})_n, Z_{k+1+n} >= 10 a.s., and prelim:eq-Z-assumption at index k+1+n; its hitting time nu' satisfies {nu' > m-k-1} = {Z_{k+1} > R, ..., Z_m > R}; the second branch of the min is used

NODE: prelim:eq-excursion-starting-below
KIND: display
TITLE: Step 4: bound for an excursion starting from below R
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:eq-excursion-starting-below@L3762-L3765
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3766-L3775
CONTRACT_ID: prelim:eq-excursion-starting-below
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z adapted to (G_m), Z_m >= 10 for all m a.s.; c > 0, K >= 1, p > 3/2; prelim:eq-Z-assumption for all m; 0 < r < p - 1/2, 1/2 < alpha < min(p - r, 1); R, A from Step 1; B from Step 3
SOURCE_QUANTIFIERS: for R, A as in Step 1 and B as in Step 3; for every probability space, filtration and process satisfying the hypotheses; for all 0 <= k < m
SOURCE_CONCLUSION: E[1{Z_m > R, ..., Z_{k+1} > R, Z_k <= R} Z_m^r | G_k] <= A^p B / (m-k)^{(p-r)/alpha} a.s.
CONSTANT_SCOPE: A, B as above
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prelim:lem-Z-supermartingale-bound#step4-time-shifted-excursion, prelim:eq-Z-bound-small-values, ext:cond-exp-tower, ext:cond-exp-pull-out, ext:cond-exp-mono
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:lem-Z-supermartingale-bound#step4-time-shifted-excursion | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3766-L3773 | conditioning on G_{k+1} first gives the bound B Z_{k+1}^p/(m-k)^{(p-r)/alpha}
EDGE: prelim:eq-Z-bound-small-values | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3770-L3775 | E[Z_{k+1}^p given G_k] <= A^p on {Z_k <= R}
EDGE: ext:cond-exp-tower | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3771-L3773 | E[. given G_k] of the G_{k+1}-conditional bound
EDGE: ext:cond-exp-pull-out | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3771-L3773 | the G_k-measurable indicator 1{Z_k <= R} is pulled out
EDGE: ext:cond-exp-mono | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3772-L3773 | the G_{k+1}-conditional bound is inserted under E[. given G_k]
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: -

NODE: prelim:lem-Z-supermartingale-bound#step5-conclusion
KIND: step
TITLE: Step 5: decomposition by the last visit below R and summation
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3777-L3786
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3777-L3786
CONTRACT_ID: prelim:lem-Z-supermartingale-bound#step5-conclusion
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: Z adapted to (G_m), Z_m >= 10 for all m a.s.; c > 0, K >= 1, p > 3/2; prelim:eq-Z-assumption for all m; 0 < r < p - 1/2, 1/2 < alpha < min(p - r, 1) (hence (p-r)/alpha > 1); R, A, B as above
SOURCE_QUANTIFIERS: there exists C = C(alpha,p,r,A,B,R), before the process; for every probability space, filtration and process satisfying the hypotheses; for all m >= 0
SOURCE_CONCLUSION: E[Z_m^r | G_0] <= min(Z_0^r, C Z_0^p/(m+1)^{(p-r)/alpha}) + C a.s.
CONSTANT_SCOPE: C = C(alpha, p, r, A, B, R)
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: prelim:eq-single-excursion, prelim:eq-excursion-starting-below, ext:cond-exp-tower, ext:cond-exp-add, ext:cond-exp-mono, ext:cond-exp-pull-out, prelim:lem-Z-supermartingale-bound#step5-series-bound
ROUTES: -
ROUTE_FOR: -
EDGE: prelim:eq-single-excursion | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3780-L3783 | first summand (no visit below R up to time m)
EDGE: prelim:eq-excursion-starting-below | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3781-L3783 | summands indexed by the last visit k < m below R
EDGE: ext:cond-exp-tower | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3781-L3783 | the G_k-conditional bounds of Step 4 are conditioned further on G_0
EDGE: ext:cond-exp-add | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3779-L3782 | last-visit partition, finite sum of conditional expectations
EDGE: ext:cond-exp-mono | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3782-L3783 | Step 4 bounds conditioned on G_0; 1{Z_m<=R}Z_m^r <= R^r
EDGE: ext:cond-exp-pull-out | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3783-L3783 | E[const given G_0] = const for the A^pB(m-k)^{-gamma} and R^r terms
EDGE: prelim:lem-Z-supermartingale-bound#step5-series-bound | Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3783-L3786 | 'we used that (p-r)/alpha > 1': the sum over k is bounded uniformly in m
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: {Z_m>R,...,Z_0>R} = {nu>m} identifies the first summand with prelim:eq-single-excursion; the last term is bounded by R^r; the paper's C(alpha,p,r,A,B,R) is C(alpha,c,p,r,K) once R, A, B are chosen

NODE: ext:conditional-jensen
KIND: external
TITLE: Conditional Jensen inequality (concave case)
STATEMENT_SOURCE: external:standard#conditional-jensen
PROOF_SOURCE: external:standard#conditional-jensen
CONTRACT_ID: ext:conditional-jensen
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: phi : [0,inf) -> [0,inf) concave, nondecreasing, extended by phi(+inf) = sup phi; X >= 0 (R-001)
SOURCE_QUANTIFIERS: for every sub-sigma-algebra of the probability space and every admissible X
SOURCE_CONCLUSION: E[phi(X) given G] <= phi(E[X given G]) a.s.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: uncited standard fact, generalized nonnegative form (the textbook form assumes integrability); invoked as 'Jensen's inequality' at L3709

NODE: ext:conditional-holder
KIND: external
TITLE: Conditional Hölder / Lyapunov inequality
STATEMENT_SOURCE: external:standard#conditional-holder
PROOF_SOURCE: external:standard#conditional-holder
CONTRACT_ID: ext:conditional-holder
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 < r < p; X >= 0 (generalized conditional expectation, R-001)
SOURCE_QUANTIFIERS: for every sub-sigma-algebra of the probability space and every admissible X
SOURCE_CONCLUSION: E[X^r | G] <= E[X^p | G]^{r/p} a.s.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: uncited standard fact (EXTERNAL_POLICY); invoked as 'Hölder's inequality' at L3733 (generalized nonnegative form under R-001; the textbook form assumes integrability)

NODE: ext:cond-exp-tower
KIND: external
TITLE: Tower property of conditional expectation
STATEMENT_SOURCE: external:standard#cond-exp-tower
PROOF_SOURCE: external:standard#cond-exp-tower
CONTRACT_ID: ext:cond-exp-tower
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: G_1 subset G_2 sub-sigma-algebras; X >= 0 (R-001)
SOURCE_QUANTIFIERS: for every sub-sigma-algebra of the probability space and every admissible X
SOURCE_CONCLUSION: E[E[X | G_2] | G_1] = E[X | G_1] a.s.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: uncited standard fact (EXTERNAL_POLICY); used implicitly when iterating supermartingale inequalities and conditioning further (generalized nonnegative form under R-001; the textbook form assumes integrability)

NODE: ext:cond-exp-pull-out
KIND: external
TITLE: Pulling out known nonnegative factors
STATEMENT_SOURCE: external:standard#cond-exp-pull-out
PROOF_SOURCE: external:standard#cond-exp-pull-out
CONTRACT_ID: ext:cond-exp-pull-out
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: P a probability measure; Y >= 0 G-measurable; X >= 0 (R-001)
SOURCE_QUANTIFIERS: for every sub-sigma-algebra of the probability space and every admissible X
SOURCE_CONCLUSION: E[Y X given G] = Y E[X given G] a.s. (0 * inf = 0); in particular E[Y given G] = Y a.s., so E[c given G] = c for constants c >= 0
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: uncited standard fact (EXTERNAL_POLICY); used implicitly for G_m-measurable indicators ('clearly equal to')

NODE: prelim:lem-Z-supermartingale-bound#step5-series-bound
KIND: step
TITLE: Uniform bound on the sum over the last visit time
STATEMENT_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3783-L3786
PROOF_SOURCE: Yang-Mills_Global.tex#prelim:lem-Z-supermartingale-bound@L3786-L3786
CONTRACT_ID: prelim:lem-Z-supermartingale-bound#step5-series-bound
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: gamma = (p-r)/alpha > 1
SOURCE_QUANTIFIERS: there exists S = S(gamma) < inf; for all m >= 1
SOURCE_CONCLUSION: sum_{k=0}^{m-1} (m-k)^{-gamma} <= S
CONSTANT_SCOPE: S depends only on gamma
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: NOT_STARTED
LEAN_REF: -
LEAN_NOTE: -
NOTE: deterministic p-series bound; closes the m-uniformity of C; the source gives only 'we used that (p-r)/alpha>1'

NODE: ext:cond-exp-mono
KIND: external
TITLE: Monotonicity of conditional expectation
STATEMENT_SOURCE: external:standard#cond-exp-mono
PROOF_SOURCE: external:standard#cond-exp-mono
CONTRACT_ID: ext:cond-exp-mono
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: 0 <= X <= Y a.s. (R-001)
SOURCE_QUANTIFIERS: for every sub-sigma-algebra G
SOURCE_CONCLUSION: E[X given G] <= E[Y given G] a.s.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: uncited standard fact (generalized nonnegative form, R-001)

NODE: ext:cond-exp-add
KIND: external
TITLE: Additivity of conditional expectation
STATEMENT_SOURCE: external:standard#cond-exp-add
PROOF_SOURCE: external:standard#cond-exp-add
CONTRACT_ID: ext:cond-exp-add
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X, Y >= 0 (R-001)
SOURCE_QUANTIFIERS: for every sub-sigma-algebra G
SOURCE_CONCLUSION: E[X+Y given G] = E[X given G] + E[Y given G] a.s.
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: uncited standard fact (generalized nonnegative form, R-001)

NODE: ext:discrete-hitting-time
KIND: external
TITLE: Discrete hitting times are stopping times
STATEMENT_SOURCE: external:standard#discrete-hitting-time
PROOF_SOURCE: external:standard#discrete-hitting-time
CONTRACT_ID: ext:discrete-hitting-time
CONTRACT_VERSION: 1
SOURCE_HYPOTHESES: X adapted to (G_n)_{n>=0}; S Borel
SOURCE_QUANTIFIERS: for every filtration (G_n), adapted X, Borel S; for all m >= 0
SOURCE_CONCLUSION: tau = inf{n : X_n in S} (inf of the empty set = inf) is a stopping time; {tau <= m}, {tau > m} in G_m; X_{tau wedge m} is G_m-measurable
CONSTANT_SCOPE: none
FROZEN_FILE: -
FROZEN_DECL: -
FROZEN_ANCHOR_ID: -
FROZEN_ABI_SHA256: -
DEPS: -
ROUTES: -
ROUTE_FOR: -
TOPOLOGY_STATUS: REVIEWED
EXTRACTOR: orchestrator/session-1
REVIEWER: slice-review/opus-3 (audits/2026-11-11-topology-slice-Z.md)
LEAN_STATUS: EXTERNAL
LEAN_REF: -
LEAN_NOTE: -
NOTE: uncited standard fact; the source asserts nu is a stopping time at L3695 without argument

<!-- BEGIN PROOF DEPGRAPH GENERATED -->
Regenerated by `proof_depgraph.py`; do not hand-edit.

### Dashboard

* Total nodes: **24**
* Frozen anchors: **2**
* Versioned statement contracts: **24**
* Total edges: **41**
* Root-closure nodes: **24**
* Dependency leaves in root closure: **13**
* Assumption boundary leaves: **0**
* External boundary leaves: **7**
* Alternative routes: **0**
* Topology review queue: **0**
* Explicit source gaps: **2**
* Coverage items: **16**; excluded: **4**

### Roots

* `lemma:gronwall` [REVIEWED; frozen] — contract `lemma:gronwall@1`
* `prelim:lem-Z-supermartingale-bound` [REVIEWED; frozen] — contract `prelim:lem-Z-supermartingale-bound@1`

### Topology review queue

* _(none)_

### Dependency leaves in root closure

* `ext:cond-exp-add` [REVIEWED] — Additivity of conditional expectation
* `ext:cond-exp-mono` [REVIEWED] — Monotonicity of conditional expectation
* `ext:cond-exp-pull-out` [REVIEWED] — Pulling out known nonnegative factors
* `ext:cond-exp-tower` [REVIEWED] — Tower property of conditional expectation
* `ext:conditional-holder` [REVIEWED] — Conditional Hölder / Lyapunov inequality
* `ext:conditional-jensen` [REVIEWED] — Conditional Jensen inequality (concave case)
* `ext:discrete-hitting-time` [REVIEWED] — Discrete hitting times are stopping times
* `lemma:gronwall#omitted-proof` [REVIEWED] — Omitted proof of the L^inf/L^1 Gronwall inequality
* `prelim:lem-Z-supermartingale-bound#step1-asymptotics` [REVIEWED] — Choice of R and A: deterministic bounds on the recursion map
* `prelim:lem-Z-supermartingale-bound#step2-H-properties` [REVIEWED] — H_m is strictly increasing and concave
* `prelim:lem-Z-supermartingale-bound#step2-concavity-inequality` [REVIEWED] — One-step decrease of H along the large-value bound
* `prelim:lem-Z-supermartingale-bound#step3-H-lower-bound` [REVIEWED] — Lower bound H_m(z^p) >= z^r (alpha m/p)^{(p-r)/alpha}
* `prelim:lem-Z-supermartingale-bound#step5-series-bound` [REVIEWED] — Uniform bound on the sum over the last visit time

### Assumption boundary leaves

* _(none)_

### External boundary leaves

* `ext:cond-exp-add` [REVIEWED] — Additivity of conditional expectation
* `ext:cond-exp-mono` [REVIEWED] — Monotonicity of conditional expectation
* `ext:cond-exp-pull-out` [REVIEWED] — Pulling out known nonnegative factors
* `ext:cond-exp-tower` [REVIEWED] — Tower property of conditional expectation
* `ext:conditional-holder` [REVIEWED] — Conditional Hölder / Lyapunov inequality
* `ext:conditional-jensen` [REVIEWED] — Conditional Jensen inequality (concave case)
* `ext:discrete-hitting-time` [REVIEWED] — Discrete hitting times are stopping times

### Uncovered graph nodes

* _(none)_

### Nodes outside every root closure

* _(none)_

### Explicit source gaps

* `lemma:gronwall#omitted-proof` [REVIEWED] — Omitted proof of the L^inf/L^1 Gronwall inequality
* `prelim:lem-Z-supermartingale-bound#step1-asymptotics` [REVIEWED] — Choice of R and A: deterministic bounds on the recursion map
<!-- END PROOF DEPGRAPH GENERATED -->
