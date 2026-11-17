# Independent pre-approval audit: YM flow from rough data, covariant Hölder norms, ℐ_T

Date: 2026-11-16. Auditor: independent Claude Opus 5.5 sub-agent, not the candidate author
(`lean-statement-audit` method). Report recorded by the orchestrator (Claude, session 7). The
auditor edited nothing in the repository; its scratch directory was deleted. Task: Stream A #28
(design items 5, 7, 8; rulings R-021, R-022).

Candidate: `formalization/candidates/InitialClass.lean.txt` (git-ignored).
Draft 1 SHA256: `796b8fcb77e08e5f6fa6c75f1ebbd0595c02dba4f9492f6d671c65fa97f01da6` (audited).

**Verdict (draft 1): one FIX REQUIRED finding (F1, Medium), no BLOCKING findings, EXCESS = 0.**
`DECLARATION_FIDELITY: PASS` pending F1; `DRAFT_ALLOWLIST: PASS` (only the theorem body is
`sorry`); `PROOF_STATUS: FROZEN_UNPROVED` once frozen. Safeguard re-check (propagator
uniqueness): holds, no gap.

| Declaration | Verdict |
|---|---|
| `IsYMFlowFrom`, `IsInitialClassFlow` | PASS WITH NOTES (F1b) |
| `covDOneForm`, `covHolderNormOf` | PASS |
| `covHolderNorm`, `covHolderNormCurv` | PASS WITH NOTES (F3) |
| `InitialClass` | FIX REQUIRED (F1) |
| `isInitialClassFlow_unique` | PASS WITH NOTES (F2) |

All seven definitions are literal (`BODY_MATCH OK`; `WELL_DEFINEDNESS`/`CHARACTERIZATION`
N/A).

## Summary of the answers

- **Faithfulness.** `IsYMFlowFrom` = `IsYMFlowOn` on (0, T] plus a C⁰_t𝒞^{−κ} curve on [0, T] with
  value A₀ representing B(t) (L1652–1653, R-022 (5)); `IsInitialClassFlow` adds the two bounds of
  L1654–1655 (R-022 (4)) and unpacks exactly into the `hB`/`hBcont`/`hF`/`hDF` hypotheses of the
  frozen propagator theorems (probe). Weights (s^{(−α+m)/2} ∧ 1), max over m ∈ {0, 1}, sup over
  s ∈ (0, T], L^∞ as sup over 𝕋², the literal sum of L2540–2545 (R-022 (1)), componentwise
  one-form derivative (R-022 (2)), ⨅ over propagations relative to B with value ⊤ when none
  exists (R-021 (1), R-022 (7)); κ fixes the propagation class, α the weight; ℐ_T uses α = −κ.
  Docstring citations correct.
- **Junk values.** Weight positive for s > 0 (no 0·⊤); dependence only on v on (0, T]; only v(s)
  is differentiated (smooth there); B(s) enters only through `act`. Reading the ⨅ as "the" norm
  relies on the DRAFT propagator uniqueness theorem, but the definitions are literal and import
  no DRAFT anchor. For α = −κ the m = 0 term is automatically finite (class bound).
- **Theorem `isInitialClassFlow_unique`: true.** The source proof (L6600–6618) uses the ∇F bound
  only via `lemma:ymgf-approximate-coulomb-gauge` (|B| ≲ t^{−κ/2}, |∂·B| ≲ t^{−κ}), both
  available from ∇^*F alone; moreover in 2-D the ∇^*F and ∇F bounds are pointwise equivalent,
  (∇^*F)₀ = ∇₁F₀₁, (∇^*F)₁ = −∇₀F₀₁ (Lean indices; probe from the frozen definitions, using the
  alternating bracket from `ι_injective`). κ < 1/2 is used (h ∈ C^{2−2κ} is C¹; the B∂B term is
  time-integrable only if κ < 1/2). Bins: SOURCE 7, STANDING 3, TYPING 1, RULED 6, EXCESS 0.
- **Safeguard re-check (ROADMAP deferral): propagator uniqueness holds in the frozen class.**
  Duality: w = v − v′ is smooth on (0, T] with ‖w(s)‖_{𝒞^{−κ}} → 0; the backward adjoint solution
  ψ (Δ_B and F_B are L²-self-adjoint since act is skew, which follows from the frozen
  `YMHSetting`: ρ orthogonal via `ρ_exp`, ad via `inner_Ad` and `mem_range_ι`) keeps ⟨w, ψ⟩
  constant; ‖ψ‖_∞ ≤ ‖φ‖_∞ (Kato; factor exp(2∫|F_B|) < ∞ in the curvature case); by Duhamel with
  |B| ≲ s^{−κ/2}, |∂·B| ≲ s^{−κ} (from `hDF`), ‖ψ(s₀)‖_{C^γ} is bounded uniformly as s₀ ↓ 0 exactly
  when γ < 1 − κ; the pairing 𝒞^{−κ} × C^γ is bounded for γ > κ; the window κ < γ < 1 − κ needs
  κ < 1/2. Not used: the weighted bound on v, `hBcont`, and (scalar case) `hF`.
- **Uses.** U1/U2 fit (subject to F1); U3 (invnorm) buildable from `IsInitialClassFlow S κ 1`
  and the propagation, still needs ∇_B F_B (item 14) and ℐ_T = ℐ_1 (stream D); U4 via the flow
  predicate plus the uniqueness theorem; U5 via `covHolderNorm(Curv)` with a smooth background.
- **Conventions.** Module header, 6 imports all in the root closure, no DRAFT imports, naming
  fine; when frozen, one declaration per module.

## Findings

- **F1 (Medium, FIX REQUIRED).** For T ≤ 0 `InitialClass` holds for every (A₀, Φ₀) ∈ 𝒞^{−κ} ×
  𝒞^{−κ}, and for T < 0 `IsInitialClassFlow` holds for every A₀, B (probes); the source has ℐ_T
  only for T > 0 (L6249; R-022 (3)). Fix: add `0 < T`.
- **F1b (Low).** The same degeneracy in `IsYMFlowFrom`/`IsInitialClassFlow`; every source use site
  states T > 0; adding `0 < T` there is optional.
- **F2 (Low).** The theorem does not need the F_B bound (the lemma needs only ∇F); keeping it
  matches R-022 (9). Docstring could say "pointwise equivalent" with the identities.
- **F3 (Low).** Reading the ⨅ as "the" norm relies on DRAFT propagator uniqueness (supported by
  the safeguard re-check); `covHolderNorm` puts no conditions on B.
- **F4 (Low, U5).** Measurability of ω ↦ `covHolderNormCurv …` (an ⨅ over an uncountable family)
  will be a proof obligation for hard theorem (v); the statement is well-formed (lower integral).

## Probes (scratch, deleted)

`IsInitialClassFlow` unpacks into the frozen `hB`/`hBcont`/`hF`/`hDF`; `negHolderNorm (−κ) 0 = 0`;
`0 ∈ negHolderSpace (−κ)`; `IsInitialClassFlow S κ T 0 0`; `IsCovHeatPropagation act κ T 0 0 0`;
`covHolderNorm act κ (−κ) T 0 0 = 0`; non-vacuity `InitialClass S κ T 0 0`; value ⊤ when no
propagation exists; not trivially 0 (`covHolderNormOf … (const c) ≠ 0`); degeneracy for T = −1
(F1); the 2-D component identities of `covDivCurvature` (F2).

## Draft 2

Draft 2 puts `0 < T` into `IsYMFlowFrom` (resolving F1 and F1b: `IsInitialClassFlow` and
`InitialClass` inherit it) and applies the F2 docstring; sha256
`89aba04074a3b7b34443c40e2389402a48dfe932be0073f70054624267b72b5d`; elaborates with only the
intended `sorry` warning.

Independent delta re-audit of draft 2 (fresh Claude Opus 5.5 sub-agent, not the author; edited
nothing; its scratch directory, which the permission system kept it from deleting, was removed by
the orchestrator after checking it held only probe files): **PASS, no new findings.** Draft 1 was
reconstructed by reverting the three changes and reproduced sha256 `796b8fcb…1da6`; `diff` shows
only the `0 < T ∧` conjunct and the three docstring changes. Probes: `0 < T` is forced by
`IsYMFlowFrom`, `IsInitialClassFlow` and `InitialClass`; the T = −1 degeneracy is refuted;
non-vacuity `InitialClass S κ T 0 0` (0 < κ, 0 < T) re-proved from the frozen definitions; the
2-D identities `covDivCurvature S A x 0 = covD S.bracket A 1 (fun y => curvature S A y 0 1) x`
and `covDivCurvature S A x 1 = -covD S.bracket A 0 (fun y => curvature S A y 0 1) x` proved.
Putting T > 0 in `IsYMFlowFrom` is faithful (L1693, L1724, L6229, L6249, L6326, L6623, L1796
all assume T > 0) and harms no use (items (ii) need t_{m+1} > t_m, R-022 (3)). The theorem's
statement is unchanged and still true; bins unchanged (EXCESS 0). F3, F4 remain as Low notes.
