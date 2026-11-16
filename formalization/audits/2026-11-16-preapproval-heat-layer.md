# Independent pre-approval audit: heat layer (covariant heat kernels and propagators)

Date: 2026-11-16. Auditor: independent Claude Opus 5.5 sub-agent, not the candidate author
(`lean-statement-audit` method). Report recorded by the orchestrator (Claude, session 7). The
auditor edited nothing in the repository; its scratch directory was deleted (`git status` clean).
Task: Stream A #22 (design items 6 and 10; ruling R-021).

Candidate: `formalization/candidates/HeatLayer.lean.txt` (git-ignored).
Draft 1 SHA256: `0c6fc2e3adcee9e9727eb8fe76f30d9bdd8cf96b00bdd3642944c19674513aff` (audited).
Draft 2 SHA256: `ab57488bd50ab94321e9efb0170092a6f2d7a1ec8ca53b5ee3f9772c5acb3ee5`: draft 1 plus
finding F6 (docstring of `IsClassicalSolOn` only; `diff` shows the single docstring change, no
code change); re-elaborated, only the 4 intended `sorry` warnings.

**Verdict (draft 1): no BLOCKING and no FIX REQUIRED findings.** `DECLARATION_FIDELITY: PASS`,
`DRAFT_ALLOWLIST: PASS` (only the 4 theorem bodies are `sorry`), `PROOF_STATUS: FROZEN_UNPROVED`.
All 10 definitions literal (`BODY_MATCH OK`, `PUBLIC_CARRIER OK`, `DEFINITION_VERDICT PASS`).
This is a pre-approval audit, not human approval or a proof-status seal.

| Declaration | Verdict |
|---|---|
| `covLap`, `covLapOneForm`, `curvAct` | PASS |
| `IsClassicalSolOn` | PASS WITH NOTES (F6, applied in draft 2) |
| `IsFundamentalSolOn` | PASS |
| `IsPropagationFrom` | PASS WITH NOTES (F2) |
| `IsCovHeatKernel`, `IsCovHeatKernelCurv`, `IsCovHeatPropagation`, `IsCovHeatPropagationCurv` | PASS |
| `existsUnique_isCovHeatKernel`, `existsUnique_isCovHeatKernelCurv` | PASS WITH NOTES (F3, F5) |
| `existsUnique_isCovHeatPropagation`, `existsUnique_isCovHeatPropagationCurv` | PASS WITH NOTES (F1, F2, F5) |

## Summary of the answers

- **Faithfulness.** Δ_A = Σ_j ∇_{A,j}∇_{A,j} (L1108), forward-parabolic sign; componentwise
  one-form Laplacian (L1443, R-021 (8)); (F X)_i = Σ_ℓ act(F_iℓ) X_ℓ (L1450; for 𝔤 the form
  [F_kj, X_j] of L1838; self-adjoint, L4766); equations L1442, L1443/L1448, L6232, L6238. Kernel
  predicate = the "i.e." clause L1454–1461 as "is a classical solution, smooth on [s,T]", joint
  smoothness on {0<s<t≤T} (R-021 (7)), pinned on the domain (R-021 (4), (5)). Propagator class:
  classical on (0,T], C⁰_t𝒞^{−κ}_x on [0,T] with value v₀ at 0 (R-021 (2)), weighted bound
  (allowed by R-021 (3)), relative to B (R-021 (1)). Probes confirm the unfoldings by `rfl`/`simp`.
- **Truth.** Kernels: uniqueness by the energy method on [s,T] (act skew; Gronwall for the
  2F term) plus continuity of the kernel in y; existence classical; joint smoothness up to
  t = T true (extend B smoothly past T; the kernel on [s,t] depends only on B on [s,t]).
  Propagator uniqueness: duality with the backward adjoint solution, bounded in C^γ for every
  γ < 1−κ via the covariant maximum principle and the bounds on B from `hDF` (|∇^*F| ≍ |∇F| in
  d = 2, so `hDF` is M₁); κ < γ < 1−κ requires κ < 1/2. Existence: Duhamel fixed point around
  e^{tΔ} in the space sup t^{κ/2}‖v‖_∞ + t^{(1+κ)/2}‖∂v‖_∞; the worst terms B∂v and Fv are
  ~ s^{−(1+2κ)/2}, integrable iff κ < 1/2.
- **Hypotheses (HARD RULE 2).** EXCESS = 0 for all four theorems. Kernel theorems: `hT`, `hB`
  SOURCE (L1440; `Ioc` per R-021 (5)). Propagator theorems: `hB`, `hBcont`, `hF`, `hDF`,
  `hv₀`/`hu₀` SOURCE (ℐ_T L1650–1658, remark L6243); `0 < κ`, `κ < 1/2` STANDING (A-004; L1049
  "κ sufficiently small", same bound as layer 4b); B RULED (R-021 (1)).
- **Non-vacuity and junk.** `[FiniteDimensional ℝ E]` gives completeness (no Bochner junk);
  interiors Ioo; rpow only at t > 0; `IsRepresentedBy` only on smooth v(t); the ∞-guard of
  `negHolderNorm` forces distributions. Probes: classical-solution predicate satisfiable and
  non-trivial (constant 1 is not a solution of ∂_tφ = φ); v ≡ 0 is a propagation of v₀ = 0 for
  B = 0; B = 0 satisfies `hB`, `hF`.
- **Downstream uses.** U1 (ℐ_T norm), U2 (invnorm) covered; U3 (hard theorem (v), smooth A⁺)
  covered once `hBcont` is derived from smoothness on [0,T] (internal lemma); U4 kernels on
  0<s<t≤T with joint smoothness; kernels for different T agree on common domains.

## Findings (none blocking)

- **F1 (Low, design note).** `hBcont` is not used by either proof route; it is source-grounded
  (not EXCESS). Keeping it is faithful; dropping it gives a stronger, still true theorem and
  lightens U3. Recommendation: keep; U3 needs an internal lemma "smooth on [0,T] ⇒ C⁰𝒞^{−κ}".
  Author's call.
- **F2 (Low, note).** The weighted bound in `IsPropagationFrom` is not needed for uniqueness;
  harmless (R-021 (3)), satisfied by the constructed solution, needed by U1/U2 anyway. Classes
  are nested in κ, so solutions for different κ agree. No change.
- **F3 (Low, optional).** The kernel theorems could assume only smoothness of B on (0,T]
  instead of `IsYMFlowOn` (L4026: YM property not needed). Current form matches L1440. Author's
  call.
- **F4 (Cosmetic).** `existsUnique_` prefix for "existence ∧ uniqueness on the domain"
  (R-021 (4)); acceptable as a project convention.
- **F5 (Info, proof load).** All four theorems need a hand-built parabolic theory (energy +
  Gronwall on 𝕋², fundamental-solution construction, smoothness up to T, weighted Duhamel fixed
  point, covariant maximum principle, B^{−κ}_{∞,∞}–B^κ_{1,1} duality); Mathlib has none of it.
  Plan as a major proof stream.
- **F6 (Cosmetic, applied in draft 2).** `IsClassicalSolOn` docstring: the equation holds at
  endpoints by continuity only when the coefficients are smooth there.

## Delta re-audit: draft 3 (new `covLapCurv`), then draft 4

At Sky Cao's request ("It may make sense to define the operator … since it will probably appear
frequently later on"), draft 3 adds `covLapCurv S act A ψ x := covLapOneForm act A ψ x +
(2 : ℝ) • curvAct S act A x (ψ x)` (the operator Δ_A + 2F_A on E-valued one-forms) and rewrites
the bodies of `IsCovHeatKernelCurv` and `IsCovHeatPropagationCurv` as
`IsFundamentalSolOn (fun t => covLapCurv S act (B t)) T q` and
`IsPropagationFrom (fun t => covLapCurv S act (B t)) κ T u₀ u`. Draft 3 sha256
`e2c0f680cd54dc646197d78e4a036d15b171b929f905b5538504afe1607bc49d`.

Independent delta re-audit (fresh Claude Opus 5.5 sub-agent, not the author; edited nothing,
scratch deleted): **PASS, no blocking or fix-required findings.** `diff` draft 2 → 3 has exactly
the three intended hunks. `covLapCurv` is faithful to L1443, L1448, L1450 and L6232 (sign
correct); binders minimal; argument order consistent with `covLapOneForm`/`curvAct`; name in
Mathlib style. Probes: the rewritten predicates are definitionally equal to the draft-2 bodies
(`Iff.rfl`); both affected theorems typecheck against the draft-2 predicates, so all four
theorems mean what they meant in draft 2; `#print axioms` standard only. Findings: F1
(docstring) "the generator of e^{sΔ^F_A}" is inaccurate (the source's generator is the
time-dependent Δ_{B(t)} + 2F_{B(t)}, L11625, and the name Δ^F_A for the operator is ours);
replacement docstring suggested. F2: records to update (done).

Draft 4 = draft 3 with the suggested F1 docstring (`diff`: docstring only), sha256
`7b749540928f938e16d8647658333aefb33d6be4fa9101ec4cd4269a9d485243`; elaborates with only the
4 intended `sorry` warnings.

## Probes (scratch, deleted)

Candidate copy elaborates (only the 4 `sorry` warnings). Probe 1 (definitions restated,
no `sorry`): `rfl` unfoldings of `covLap`, `covLapOneForm`; `curvAct` component by `simp`;
ρ_* action `rfl`; `interior_Ioc`, `interior_Icc`; constants solve the B = 0 equation;
`¬ IsClassicalSolOn (fun _ f => f) (Ioc 0 T) (fun _ _ => 1)`; `hF` for B = 0 — all pass.
Probe 3: `negHolderNorm (-κ) 0 = 0`, `0 ∈ negHolderSpace (-κ)`,
`IsCovHeatPropagation act κ T 0 0 0`, `IsYMFlowOn S (Ioc 0 T) 0` — all pass.
