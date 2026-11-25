# Proof audit: §8.4 trichotomy e1, internal (#105)

One worker job (J23), audited once by an independent Claude Opus 5.5 agent that did not write it (read-only). Verdict: **PASS WITH NOTES**; no defect found.

The statement is the S30-I draft `trichotomy_one`. Its independent review found it ready for the author, but the author has not approved it yet. This is an internal theorem (`Proofs.trichotomy_one_internal`), not the source result.

---

# Proof audit J23 (#105): `Proofs.trichotomy_one_internal` (e1, TeX L10129–10137)

Object: snapshot `scratchpad/jobs/snap-W31/TrichotomyOne.lean` (299 lines). It is byte-identical to the live
`mathlib_project/YangMillsGlobal/LocalTheory/TrichotomyOne.lean` (`diff` empty).
Fixed statement: `scan30/I/DraftI.lean` L87–117 (`trichotomy_one`). Review: `scan30/I/review/review.md` §2
(READY FOR AUTHOR, not yet author-approved).

**Verdict: PASS WITH NOTES.**

## 1. Statement

- Text diff of snapshot L54–84 against draft L87–117: exactly two lines differ, the docstring's leading
  `Internal. ` and the name `trichotomy_one_internal`. Everything else is verbatim, including whitespace.
- Exact-type `example`: I copied the draft binder text verbatim into `namespace YangMillsGlobal.Section8Review`
  (checked by `diff`) and closed it with `YangMillsGlobal.Proofs.trichotomy_one_internal S`. I appended it to a
  scratch copy of the snapshot, so the theorem was re-elaborated from source rather than read from the built
  olean. `nice -n 5 lake env lean`: exit 0, with no errors and no warnings (the unused-variable linter was
  silent too).

## 2. Forbidden constructs and form

- No `sorry`/`admit`/`axiom`/`opaque`/`native_decide`/`implemented_by`/`extern`/`unsafe`/metaprogramming,
  no `set_option`, no `private` declarations (grep).
- Module form: `module`, then `public import` (frozen interface modules only), plain `import` for the proof-only
  modules, and `public section`. There are no definitions, so no `@[expose]` is needed. The file has 299 lines.
- Longest line: 97 Unicode characters (counted in code points; no line exceeds 100).
- Import closure: 317 project modules. Every one except the audited file is tracked on `main`. None of them is
  `Frozen/Main/GlobalSoft`, `Frozen/Main/GlobalHard` (the only `DRAFT_SORRY` anchors in
  `frozen-anchors.json`) or their providers `Proofs.Main.GlobalSoft/Hard`. None is an untracked
  `Deterministic/LargeHiggs*` or `HiggsRemainderClosing` module. The only `Proofs.*` modules in the closure are
  implementations of SEALED anchors: Section7 CovariantSchauderOne/Two, Heat ExistsUnique*, and Renorm.

## 3. Soundness

- **Schauder steps.** The proof uses the frozen exports `Section7Draft.covariant_schauder_one`/`_two` through
  `import YangMillsGlobal.Frozen.Section7.CovariantSchauder{One,Two}` (both SEALED). It never imports a
  provider directly. Parameters:
  - Spatial: α = 0, undifferentiated form, applied to φ = DG = ∇_{B,i}(L g). This gives
    nlBlockNorm₀(DG) ≤ C₁ Λ ‖DG‖_∞.
  - Temporal: (α, β, r) = (−2, −1+2κ, ofReal(rOf ϰ)), derivative form, applied to φ = G = L g. This gives
    K·nlBlockNorm₋₂(DG) ≤ C₂ Λ K^{−β+2/r} ‖G‖_{C^{β/2}L^r}.
  - These are the source's choices: (local:eq-trichotomy-r4) and (local:eq-trichotomy-r3) with
    (α, β, m) = (−2, −1+2κ, 1).
  - Side conditions: −2 < β ≤ 0, 1 < 2+β, and 1 ≤ r. The premises slice-C¹, `Integrable G` and `Integrable DG`
    come from `isParabolicC10On_of_solBlockNorm_ne_top` and from finiteness of the joint sup on the
    finite-measure cylinder. These are discharged only in the branch X < ⊤.
- **Equivariance step.** F = L(∇g) and DG = ∇(Lg) agree on (0,T] by `parabolic_and_timeReg_linear_of_rep`
  (word `[some i]`). `dyadicDuhamel_congr_Ioo` then transfers the Duhamel term. The time-regularity lift gives
  ‖Lg‖ ≤ C_L‖g‖. Its finiteness premise is discharged from X < ⊤.
- **Min-factor.** The proof splits on `le_total (N/K) (K/N)`.
  - Spatial branch: K^{−2}N^{1+κ} ≤ K^{−1}N^{3κ}(N/K). This uses N^κ ≤ N^{3κ} since N ≥ 1.
  - Temporal branch: K^{−1}K^{−β+2/r}N^{β+κ} ≤ K^{−1}N^{3κ}(K/N). It uses −1−β+2/r = 2/r−2κ ≤ 0, from
    `hRecip`: 2/r ≤ 2κ, since 1/r = ϰ¹²⁸ ≤ ϰ⁶⁴. This is the source's "1/r ≪ κ".
  - The resulting q0 bound T^{−δ}K^{−1}N^{3κ}min(·) is closed by `eventually_trichotomy_q0_closure` with p = 1
    (≥ 1−2κ). That lemma is landed and already used by the sealed e3. Its margin
    2δ + 2θ + 4κ ≤ θ′(1−2κ) is checked there with δ, κ, θ ≤ θ′/16.
- **T^{−δ} and T₀.** `hLoss` (Λ ≤ ofReal T^{−δ}) replaces the Schauder loss factor. The closure lemma absorbs
  T^{−δ} through `isGreatest_lowDyadicScale hT hT₀`, which needs T ≤ 1/128. With T₀ = 1/128, `hT₀` also
  provides the frozen Schauder premise T ≤ 1/128. This is the same choice as the sealed e3.
- **Quantifier order.**
  - C = max(1, C₁, C₂) · C_L · D is fixed after C₀, ϰ, χ and L. Here C₁ depends on (C₀, ϰ, 0, χ), C₂ on
    (C₀, ϰ, −2, β(ϰ), r(ϰ), χ), C_L on L, and D on ϰ.
  - C is fixed before T, A₀, B, p, j, k, g, i and the kernels q / p′. `0 < C` holds by positivity.
- **One constant for both kernels.** Both conjuncts go through the same `hKernel` with the same C. Each uses the
  `.1` and `.2` (kernel-form) projections of the same `hSpatial`/`hTemporal` instances.
- **Junk values.**
  - `⊤ * 0`: if X = ⊤, then bound = ⊤ by `ENNReal.mul_top`. This is legitimate because ofReal C > 0 and both
    rpow factors are positive (base 2^j ≥ 1). The case X = 0 is handled by the general argument.
  - Every supremum is an `ℝ≥0∞` `iSup`, so there is no real `iSup`.
  - rpow: the bases are T > 0 and K, N ≥ 1. `Real.rpow_zero` is used only for exponent 0.
  - Bochner: integrability of G and DG is proved before the Schauder estimates are applied. A non-integrable F
    could only make the left side 0. F equals DG on (0,T], and DG is integrable when X < ⊤.
- **Unused hypotheses.** I traced every statement hypothesis to a use: hT, hT₀, hB (A₀ through hB), hLoss, hp,
  hj, hk, hSeparated, the equivariance hypothesis hL, hq and hp′. The re-elaboration produced no linter
  warnings.

## 4. Private helpers

There are none. The file contains exactly one declaration, the internal theorem. Every helper it uses is an
existing landed library lemma.

## 5. Axioms

`#print axioms YangMillsGlobal.Proofs.trichotomy_one_internal` gives `[propext, Classical.choice, Quot.sound]`.
This is from a fresh re-elaboration of the snapshot.

## 6. Comparison with sealed e2/e3 (notes only; none is a defect of the proof)

- N1. **`T₀` form.** e1 has `∃ T₀ ∈ Ioc 0 (1/128)`, while e2 and e3 have `∃ T₀, 0 < T₀`. The review flagged this
  as an author's choice. e1's form is stronger, and both proofs pick 1/128.
- N2. **`0 < C`.** e1 has `∃ C, 0 < C ∧ …`, while e2 and e3 have a bare `∃ C`. e1's form is stronger.
- N3. **Kernel predicate.** For p, e1 writes `IsCovHeatKernel (higgsAct S)`, while e2, e3 and the §7 Schauder
  anchors write the unfolded `(ContinuousLinearMap.coeLM ℝ).comp S.ρStar`. `higgsAct` is a reducible `abbrev`
  of exactly that term, so the two are definitionally equal (the proof passes `hp` directly). The difference
  is cosmetic only.
- N4. **Duhamel forms.** e1 quantifies both forms inside the conclusion (`∀ q, IsCovHeatKernelCurv → …` and
  `∀ p', IsCovHeatKernel oneFormAct → …`), as e2 does. e3 has only the p′ form, as a binder, matching the
  source remark that e3 is stated only for D. The conventions are consistent.
- N5. **`let` in the statement.** e1 uses `let F` and `let bound` in the statement, while e2 and e3 inline these
  expressions. This is cosmetic.
- N6. **Proof route.** e1 consumes the frozen §7 anchors directly. Sealed e3 goes through the internal
  `eventually_section7_dyadic_unweighted_analytic_inputs` and the min^{1−2κ} exponent. e1 uses exponent 1,
  which is the source's q0 exponent. Both close through the same `eventually_trichotomy_q0_closure`.

## Notes for the orchestrator

- A1. The fixed statement is READY FOR AUTHOR but not yet approved. The internal theorem must not be reported
  as the source result, and must not be sealed, until the author approves the exact text. That approval
  includes the review's points: M and W_M are omitted, which makes the theorem stronger than the literal
  lemma, and the N1 form. Any text change requires the internal statement to be re-synced.
- A2. The proof lives in `LocalTheory/TrichotomyOne.lean` under `YangMillsGlobal.Proofs`. After approval, a
  freeze would need an implementation module (likely `Proofs/Section8/TrichotomyOne`) wrapping this theorem.
  It should consume this file as a non-anchor library module, which is permitted.
- A3. Not re-run by me (outside the auditor's allowed commands): `lake build`, `leanchecker`,
  `lint_forbidden.py`, `check_lean_modules.py`. The worker reports them as passing.
