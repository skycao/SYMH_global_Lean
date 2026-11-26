# Proof audits, wave 52: #100 H7 pieces, C2 candidate, H5, H13

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited. The lead checked each statement textually against its reviewed or repaired target.

The vocabulary file `Global/OrdinaryPreparation.lean` was written by the lead as a verbatim
transcription of the reviewed plan vocabulary (`Split`, `IsPrepared`). It was checked by
whitespace-normalized comparison with the plan text; the only addition is the elementwise
matrix-norm scope, the same one used by the frozen `IsHolderGauge`.

## J204 — measurable rough restart and terminal gauge (H7)

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files: `Global/MeasurableRoughRestart.lean` (1081 lines), `Global/MeasurableTerminalGauge.lean` (1414 lines).
- Forbidden constructs: none. Module form OK.
- Imports: the closure (323 project modules) reaches no `Proofs/Main/` or `Frozen/Main/` module.
- HARD RULE 2: every public conditional helper (Picard contraction, flat-history unpacking, gauge ODE/trace, curvature propagation) is discharged inside the two files. `measurable_terminalRoughBackground_internal` has only data hypotheses. The unused `Measurable K` premise is part of the reviewed target.
- Definitions and topologies are honest:
  - the local jet-space instances are the global `instNormedSpaceTorusC1`;
  - `IsBackgroundRestartPath_internal` is the genuine mild equation;
  - `matrixGaugeOperatorTopology` (private) is the linfty-op metric topology, which is equal to the standard one in finite dimension;
  - the main theorem's matrix Borel structure is the standard elementwise one.
- Naming and docstrings: OK.
- Notes:
  - The proof builds a smooth extension of `B` through `2·T x` (`exists_measurable_roughYMFlow_extend_internal`). The reviewed target does not ask for it and the conclusion drops it. The lead confirmed that the target has no such clause. The lemma remains available for the H7 assembly.
  - The public `measurable_matrixTerminalGauge_pos_internal` is stated against a private local topology; it is consumed only in its own file.
- Lead's checks: the statement matches the reviewed target (whitespace-normalized). The gate re-checks the build and axioms.

## J206 — measurable deterministic pair (H7)

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- Files: `Global/MeasurableDeterministicPair.lean` (1166 lines), `Global/MeasurableDeterministicPairGraph.lean` (832 lines).
- Forbidden constructs: none. Module form OK. Both files are under 1500 lines.
- Imports: the transitive closure (468 modules) reaches neither `global_soft_v1` nor `global_hard_v1`.
- HARD RULE 2: `measurable_deterministicSystem_internal` has only data hypotheses. The one conditional helper, `measurable_deterministicSystem_of_graph_internal` (it assumes the graph is Borel), is internal and is discharged unconditionally in the graph file.
- Definitions are faithful. `deterministicPairGraph_internal` is stated with the frozen `IsDeterministicBackground`/`IsDeterministicSystemSol` and the finite-norm conditions, and `pairGraph_mem_iff` shows that the countable dense tests encode exactly those predicates. The σ-algebras are honest Borel structures. `c₁` is the sealed existence constant.
- Naming and docstrings: all 15 public declarations are `_internal` with docstrings.
- Notes:
  - file-local `private local instance` declarations (Prop-valued, statements unaffected);
  - unused data hypotheses;
  - some lines of 101–113 characters (cosmetic, not checked by any tool).
- Lead's checks: the statement matches the reviewed target (whitespace-normalized). The worker reports clean builds and standard axioms; the gate re-checks both.

## J208 — C2 full-range dyadic projection (candidate)

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryDyadicProjection.lean` (1377 lines).
- Statement: `heat_flow_norm_sol_norm_candidate` matches the review-corrected target: the 𝔤-valued connection clause with `S.bracket`, the scalar Higgs clause, the full range `2δ_loss ≤ β < ν ≤ 1`, and ε₁ chosen before β, ν. Splitting it into two `∀ J` clauses is logically equivalent.
- Source fidelity: `le:heat_flow_norm_sol_norm`, TeX L13557–13569. The exponents, horizon and parameter hierarchy match. The source states the one-form estimate for a general one-form; the 𝔤-valued specialization is the review's decision.
- Definitions: `IsDyadicSum` and `dyadicJetBound` are faithful and not vacuous. The tsum is the distributional sum whenever the bound is finite.
- Forbidden constructs: none. Module form OK. Imports avoid the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - For the freeze review: `IsDyadicSum` requires every piece to be C^∞, which narrows the source. The consumers (L13540–13554, L14443) must supply smooth pieces, or the narrowing is recorded as a deviation.
  - The scalar clause does not use `T`.
- Lead's checks: the statement was compared with the corrected target. The gate re-checks the build and axioms.

## J209 — H5 joint regulated restart response

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryRestartResponse.lean` (1435 lines).
- Statement history (internal, the lead decides):
  - The review corrected the plan's per-state a.s. conclusion into a measurable event `C`, causality, a.s. membership for every cylindrical Wiener process, and pathwise identification on `C`.
  - The worker then showed the corrected last clause false for arbitrary paths: a perturbation off the countably many observation times stays invisible to `C`.
  - The lead accepted the repair, which adds two path conditions: every time slice is a distribution, and the path is continuous in time for each test function.
  - The statement takes a measurable background-and-kernel family, as the review asked.
- Statement checks:
  - The hypotheses are exactly the `IsPrepared` fields used; nothing in the plan's version is lost.
  - Both path conditions hold for every sample of a cylindrical Wiener process (`IsCylindricalWiener.isDistribution_apply`, `hW.continuous`), so the clause is usable downstream.
  - `C` is a genuine countable intersection of mode-bound and Cauchy sets.
- No junk-value shortcut: the fallbacks matter only off `C`, and on `C` the representations are proved from continuity.
- Forbidden constructs: none. Module form OK. Imports avoid the DRAFT_SORRY anchors. HARD RULE 2 OK (the conditional private helper is discharged in the file). Naming OK.
- Notes:
  - N1 (fixed by the lead before landing): the statement def lacked `@[expose]`.
  - N2: the last clause could also export continuity of the represented fields.
  - N3: `0 < kappaOf ϰ` is unused.
  - N4: consumers must supply joint measurability of `q`/`p` (from H7) and `0 < cap ≤ 1/128`.

## J210 — H13 measurable causal closed-step kernel

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryRestartCausalKernel.lean` (329 lines).
- Statement: equal to the reviewed target up to whitespace (lead's check). Every clause has content:
  - `D` is the strict-sublevel rational-checkpoint lifetime. It is measurable and strictly causal, and it equals `ordinaryLifetime` under compatibility and downward closure; both hypotheses are used.
  - `A` and `H` are genuine linear maps built with `Basis.constr` on a Hamel basis from countably many Fourier-mode limits.
  - Negative-Hölder convergence recovers each mode via the time-one heat flow. The frozen ⊤ convention of `negHolderNorm` is used correctly, and `IsDistribution` with the Fourier expansion gives `A = a`.
- Forbidden constructs: none. Module form OK. Imports avoid the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - The limit clause uses only `IsDistribution`, not the full `negHolderSpace` membership.
  - Consumers supply the link from `G q` to `certifiedAt`.
  - The Hamel basis is a noncomputable choice; the results are unique on the convergence set.

