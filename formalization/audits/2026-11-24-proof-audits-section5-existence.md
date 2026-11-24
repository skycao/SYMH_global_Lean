# Proof audits: Section 5 existence (#103)

Five independent audits by Claude Opus 5.5 agents that did not write the code (read-only). All returned PASS WITH NOTES, and none blocks the seal.

| Audit | Object | Verdict |
|---|---|---|
| W28-J9 (1) | `SystemShortTime.lean`, first `SystemShortTimeRegularity.lean`: weighted fixed point, traces, flat-to-system assembly; review of the two remaining statements | PASS WITH NOTES |
| W28-J9 (2) | `exists_shortTime_deterministicFlatCorrections` and the flat Duhamel restart | PASS WITH NOTES |
| W28-J9 (3) | rest of `SystemShortTimeRegularity.lean` and `SystemShortTimeForcing.lean`: forcing bound, finite jets, `exists_deterministicSystemSol_short_of_linearHiggs_finite` | PASS WITH NOTES |
| W29-J15 | `deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace` (appended to `SystemEstimates.lean`) | PASS WITH NOTES |
| W29-J16 | the provider `Proofs/Section5/DeterministicSystemExistence.lean` | PASS WITH NOTES |

The import clash that audit W28-J9 (3) reported (`deterministicForceJetSize.eq_1`, between `SystemExistence` and the short-time modules) came from stale build files in the worker checkout. A fresh build of the root, which imports all of them, succeeds, and a direct probe importing both modules elaborates.

---

# Audit W28-J9 (issue #103, §5, partial delivery): short coupled solution at the rough face

Auditor: independent Claude (Opus 5.5) subagent. I am not the author. I edited nothing in the repository.
Objects: `mathlib_project/YangMillsGlobal/Deterministic/SystemShortTime.lean` (462 lines) and
`SystemShortTimeRegularity.lean` (219 lines). Both are byte-identical to the snapshots in `jobs/snap-W29/`.
I also reviewed the two remaining statements in `jobs/J9-remaining.md`.

## Checks run

| Check | Result |
|---|---|
| `diff` of the snapshots against the live files | identical |
| grep for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `set_option`, `elab`, `macro`, `syntax`, `run_cmd`, `opaque`, `constant` | none |
| lines longer than 100 characters | none |
| `python3 scripts/check_lean_modules.py --files <both>` | `PASS (2 Lean files…)` |
| `python3 scripts/lint_forbidden.py` | `FORBIDDEN-LINT OK (812 files)` |
| transitive project import closure against the 7 DRAFT_SORRY anchors and their 7 provider modules in `frozen-anchors.json` | 290 and 115 modules; no hits |
| `lake env lean` scratch: `#print axioms` of all 7 public theorems | `[propext, Classical.choice, Quot.sound]` for each |
| `lake env lean` scratch: both remaining statements (bodies `sorry`) plus the assembly of the reviewed theorem `exists_deterministicSystemSol_short_of_linearHiggs_finite` from them | exit 0; only the two `sorry` warnings; assembly axioms `[propext, sorryAx, Classical.choice, Quot.sound]` |

The assembly I wrote myself proves the exact conclusion of the reviewed theorem from the two
remaining statements. It uses the delivered `roughFlatJetDuhamel_shortTime_zeroTraces` and
`isDeterministicSystemSol_shortTime_of_flat`, plus the existing `isDeterministicBackground_mono_horizon`,
`isCovHeatPropagation_mono_horizon`, `deterministicContinuityNorm_mono_horizon` and
`isDeterministicSystemSol_mono_horizon` (`SystemRestriction.lean`). This confirms the worker's claim.

## (A) Audit of the delivered lemmas: PASS WITH NOTES

Every public declaration has an "Internal (L…)" docstring and a distinct name. None is named or
reported as the source result. The forcing estimates in `exists_shortTime_weightedFlatJet_pair` and
`exists_shortTime_weightedForce` are hypotheses of conditional internal lemmas, which the rules allow.
All files use the module form (`module`, `public import`/`import`, `public section`). The two forces are
`@[expose]`. The local instances do not leak.

Soundness:
- **Fixed point** (`exists_shortTimePairFixedPoint`, `exists_shortTime_weightedFlatJet_pair`). This is a
  standard Banach contraction on the closed unit ball of a product of `C(Icc 0 s, ·)`. The horizon `s`
  is chosen so that `C s^(1-b) max(1,M,L) < 1`. The γ-component uses `s^(1+γ-b) ≤ s^(1-b)` (γ ≥ 0, s ≤ 1).
  The hypotheses can be satisfied (N = 0, and the intended N from the force lemma). The conclusion holds
  on all of `Icc 0 U`.
- **Force extension** (`exists_shortTime_weightedForce`). N = `t^b • A(t, r z)` for t > 0 and 0 at t = 0,
  where r is the radial projection onto the unit ball. Junk check: at t = 0 the bound is
  `M * 0^(b-β) = 0`, which is legitimate because b - β > 0. Continuity at the face uses the squeeze
  with `M t^(b-β) → 0`. No negative-exponent `rpow` is evaluated at 0. The bounds hold for all z, which
  is what the fixed-point lemma needs, and the Lipschitz bound is stated on the ball.
- **Zero traces**. `v 0 = 0` comes from `integral_same`; this is exactly the `C 0 = 0` convention of the
  reviewed statement. The uniform trace and the weak zero trace both come from a continuous value path
  with R(0) = 0. b < 1 is required, which excludes the non-integrable junk regime.
- **Assembly into the system** (`isDeterministicSystemSol_shortTime_of_flat`). The two defined forces
  match their names and docstrings. The proof shows `flatLap C + shortTimeConnectionFlatForce = covLapCurv(B) C
  + deterministicConnectionForce(B, C, H)` (current at B + C, as in the frozen force). It also shows
  `flatLap R + shortTimeHiggsFlatForce = covLap(B) R + deterministicHiggsForce(B, C, H)`. The weak trace of
  L + Lreg + R is Hrough₀ + (H₀ − Hrough₀) + 0. Integrability is proved, not assumed.
- **Regularity and half-window lemmas** (`map_roughFlatJetDuhamel_shortTime_value`,
  `isClassicalSolOn_shortTime_of_roughFlatJetDuhamel`, `exists_shortTime_terminalJet_le_of_halfWindow`).
  Their hypotheses are satisfiable by the intended data (for the half-window lemma, J = 0 and F = 0
  already satisfy them). The constant K is independent of T, α, A, D and R. Only U depends on them.
  No hypothesis is contradictory.

Notes (none blocks):
1. In `exists_shortTime_terminalJet_le_of_halfWindow`, `0 ≤ R` (named `hR`) is introduced but never
   used, and it is implied by `‖(J o).1.1‖ ≤ R`. The extra hypothesis is harmless.
2. `weakTrace_of_shortTime_propagation` (private) duplicates a private helper in `SystemEstimates.lean`,
   as the worker reported. A later cleanup could make one copy public.
3. `isClassicalSolOn_shortTime_of_roughFlatJetDuhamel` requires `P` and `E` in the same universe `u`.
   Applying it to the product correction `OneFormVal 𝔤 × V` therefore needs the background data
   packaged in `Type (max u₁ u₂)`. This is workable, but whoever proves the first remaining statement
   should know about it.
4. The worker reported 274 modules in the import closure; my count is 290 for `SystemShortTime`. The
   difference comes from concurrent edits to imported files (`SystemRestriction.lean` is also modified
   in the working tree). Neither closure contains a draft anchor or provider.

## (B) Remaining statements

### B1 `exists_shortTime_deterministicFlatCorrections`: READY (text unchanged)

- **Hypotheses.** They are identical to those of the reviewed theorem. Nothing is a proof step,
  estimate or bundle.
- **Conclusion.** There exist b ∈ (1/2+κ, 1), U ≤ T and forcing paths f, g. Their Duhamel jets C and R
  solve the flat-expanded equations classically on (0, U], and they lie in the weighted unit ball.
  The weights are value 1 and derivative `t^(1/2)` for C (`roughJetWeight 0`), and value `t^(κ/2)` and
  derivative `t^((1+κ)/2)` for R (`roughJetWeight (κ/2)`). These match the scan (scale 0 for C, κ for R).
- **Truth of the exponent β = 1/2+κ.** I read the definitions:
  - `covLapZerothOrder` contains only `divFlat B` (`∑ ∂_j B_j`) and `B²`, plus curvature in the
    one-form version.
  - `backgroundDeturckForce` uses only `covD`.
  - `deterministicHiggsForce` has no divergence of C.

  So no full ordinary gradient of B enters, as the scan requires. The term sizes on the ball are:
  - current `H ∇_{B+C} H`: `t^{-1/2-κ}` (the worst term);
  - B-drift `B ∇R`: `t^{-1/2-κ}`;
  - `[F_B, C]`: `t^{-(1+κ)/2}`;
  - `div B · R` and `|H|²H`: `t^{-3κ/2}`;
  - `C ∇_B H`: `t^{-(1+κ)/2}`.

  All are at most `t^{-(1/2+κ)}` on (0, 1], and b < 1 needs κ < 1/2. The ingredients exist:
  `exists_weighted_norm_ymFlow` and `exists_weighted_norm_divFlat_ymFlow` take the `covDivCurvature`
  bound that `IsDeterministicBackground` supplies.
- **Junk loophole.** None. b < 1 excludes non-integrable Duhamel integrals. The trivial choice
  f = g = 0 fails because the Higgs current of L + Lreg is nonzero in general.
- **Composition.** Checked by elaboration (see above).
- **Proof notes.** The proof will need:
  - small glue lemmas to read `IsClassicalSolOn` and `flatLap` through the projections of the
    product `OneFormVal 𝔤 × V`;
  - the universe alignment of note A3;
  - conversion of the ess-sup norms `hLfin` and `hLregfin` to pointwise bounds, which follows from
    continuity of L and Lreg on (0, T].

### B2 `exists_shortTime_deterministicFiniteJets`: READY (text unchanged)

- **Honesty.** `hFirst` and `hSol` are the conclusions of B1 together with the delivered assembly.
  This is allowed because the lemma is a conditional internal one with a distinct name. Its conclusion
  (finite second covariant words near 0) is the hard step itself, not a restatement of it.
- **Unconstrained b, f, g.** b carries no hypothesis and f, g are arbitrary. This is harmless. The
  conclusion depends only on C and R as functions, which `hSol` forces to be a genuine classical
  solution on (0, U] with the first-jet bounds of `hFirst`. The jet structure only ensures that the
  `.1.2` component is the true spatial derivative. If b is a junk value, `hSol` still constrains C
  and R, and the conclusion stays true.
- **Truth.** This is an interior parabolic estimate on [t/2, t]. I checked the scaling the worker plans
  to use with X = `t^{1/2} ∇_B C` and Y = `t^{(1+κ)/2} ∇_B R` (t fixed on the window):
  - The largest drift on the first jet of (X, Y) is the current term `H ∇²R` in the X equation:
    `t^{1/2} t^{-κ/2} t^{-(1+κ)/2} = t^{-κ}`. This is `D t^{α-1/2}` with α = 1/2 − κ > 0.
  - B-drift and potential terms are `t^{-κ/2}` and `t^{-κ}`.
  - The Y equation couples to `∇X` with an O(1) coefficient.
  - Every remaining term is at most `t^{-1}`. This includes `∇H ∇H`, `H ∇²L` (j = 2 of `hLfin`),
    `[∂_t B, C]`, `∇_B F_B · C` and `[F_B, X]` with X bounded.
  - Only j ≤ 2 of L and Lreg is needed, because their equations are subtracted.
  - The left value `‖X(t/2)‖` and `‖Y(t/2)‖` is bounded by `hFirst`.

  The terminal output `t^{1/2}‖J(t)‖` then bounds `t‖∇_B²C‖` and `t^{(2+κ)/2}‖∇_B²R‖`. This matches the
  j = 2 weights `t^{(2+a)/2}` of `deterministicContinuityNorm`.
- **Quantifiers.** W depends on the data, which is allowed: the reviewed statement only says
  ∃ U ∈ Ioc 0 T.
- **Proof note.** The proof still needs a flat Duhamel restart of the differentiated pair on [t/2, t],
  derived from classical smoothness. Covariant versions exist
  (`eq_integral_isCovHeatKernel_add_duhamel_of_isClassicalSolOn`, `RoughBackgroundScalarDuhamel.lean`).
  A flat restart for a general smooth forced solution may need a new lemma. That affects how much
  proof work remains, not whether the statement is ready.

## Summary

(A) PASS WITH NOTES (notes 1–4: an unused, implied `hR`; a duplicated private weak-trace helper; the
same-universe restriction in the regularity lemma; a difference in the closure count). (B) Both
remaining statements are READY as written. Together with the delivered lemmas and the existing horizon
restrictions they compose into the reviewed theorem `exists_deterministicSystemSol_short_of_linearHiggs_finite`.
I checked this by elaboration.

Scratch files were in `jobs/audit-J9-scratch/` and have been deleted.

---

# Audit W28-J9 second delivery (issue #103, §5 short-time construction)

Auditor: independent Claude (Opus 5.5) subagent. I am not the author. I edited nothing in the repository.
Objects: the snapshots `jobs/snap-W29b/SystemShortTime.lean` (1229 lines) and
`jobs/snap-W29b/SystemShortTimeRegularity.lean` (345 lines).

**Verdict: PASS WITH NOTES.**

## Checks run

| Check | Result |
|---|---|
| Delivered `exists_shortTime_deterministicFlatCorrections` against the READY text in `J9-remaining.md` (whitespace-normalized comparison) | identical |
| The same, as an exact-type `example` in a scratch file, closed by the delivered theorem | elaborates |
| Remaining `exists_shortTime_deterministicFiniteJets` (report) against `J9-remaining.md` (whitespace-normalized) | identical |
| `diff` of snap-W29 against snap-W29b | the 3 removed lines are 2 module-docstring lines and the `open scoped` line (now also opens `TensorProduct`). In `SystemShortTime`, everything else is imports or new code after line 456. `SystemShortTimeRegularity` has additions only. No previously audited declaration changed. |
| grep for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `set_option`, `elab`, `macro`, `syntax`, `run_cmd`, `opaque`, `constant` | none |
| Longest line (Unicode code points) | 99 and 97. Byte-counting `awk` shows lines over 100; these are multibyte characters, not violations. |
| `python3 scripts/check_lean_modules.py --files <both>` | `PASS (2 Lean files, 0 comparator configurations)` |
| `python3 scripts/lint_forbidden.py` | `FORBIDDEN-LINT OK (815 files)` |
| Transitive project import closure against the 7 DRAFT_SORRY anchor modules and their 7 provider modules (`frozen-anchors.json`) | 308 and 115 modules, no hits |
| `lake env lean` on a copy of each snapshot | exit 0, no output, for both |
| `lake env lean` assembly scratch | exit 0; only the `sorry` warning of the remaining statement |
| `#print axioms` | see below |

`#print axioms` results:
- `exists_shortTime_deterministicFlatCorrections`, `isClassicalSolOn_shortTime_map_flat` and
  `shortTime_flatDuhamel_of_classical`: `[propext, Classical.choice, Quot.sound]`.
- The audit assembly: `[propext, sorryAx, Classical.choice, Quot.sound]`. The `sorryAx` comes only from
  the remaining statement.

## 1. Statement and public surface

- `exists_shortTime_deterministicFlatCorrections` is exactly the READY statement. `#check` shows it is
  polymorphic in separate universes for `𝔤` and `V`.
- Two other public theorems were added. Both carry an "Internal (L6921)" docstring and a distinct name,
  and neither is presented as a source result:
  - `isClassicalSolOn_shortTime_map_flat` applies a continuous linear map to a classical flat equation.
  - `shortTime_flatDuhamel_of_classical` is a flat Duhamel restart on a closed slab `[a, b]` from
    `ContDiffOn 2` and an interior `HasDerivAt`.
- Their hypotheses are regularity data and the equation itself, not proof steps. They can be satisfied
  (for example by any smooth solution), so they are not vacuous.
- Everything else is new and `private`: the polynomial, scaling, data bound, force map and product
  regularity helpers. Local instances stay local.

## 2. The removed lines

Only the module docstring (reworded) and the `open scoped` line changed. No audited statement changed.

## 3. Rules

- No forbidden construct and no `set_option`.
- Both files use the module form; the checker passes.
- Both files are under 1500 lines, and no line exceeds 100 code points.
- Neither file imports, directly or transitively, a draft anchor or provider.

## 4. Soundness review

- **Force identification** (`shortTimePoly_raw`). Elaboration checks that the polynomial, at unit scale
  data, equals `(shortTimeConnectionFlatForce, shortTimeHiggsFlatForce)` pointwise for C¹ jets. The first
  audit had already matched these forces to the frozen system through `isDeterministicSystemSol_shortTime_of_flat`.
- **Rescaling** (`shortTimePoly_scale`). The scaling uses `a = t^{κ/2}` and `s = t^{1/2}`, applied as
  (value, `s` × derivative) for `C` and (`a` × value, `a·s` × derivative) for `R`. It gives the common
  factor `s·a·a = t^{1/2+κ} = t^β`.
- **Coefficient bounds.** All scaled coefficients are bounded on (0, T] (`exists_shortTime_dataBound`):
  - `a·B` by `exists_weighted_norm_ymFlow`.
  - `a²·divFlat B` by `exists_weighted_norm_divFlat_ymFlow`.
  - `a·s·F_B` by the curvature sup in `hB`.
  - `a·L` and `a·s·∂L` by the covariant jet bounds. Here `∂ = ∇_B − ρ(B)`, and the `ρ(B)L` term carries
    `t^{(1−κ)/2} ≤ 1`.
  - The scalars `a`, `s`, `s/a`, `a²`, `s·a²` and `a·s`, each at most 1.
  No ordinary gradient of `B` enters, which is as the first audit required.
- **Compactness** (`exists_shortTime_forceMap`). Because the spaces are finite-dimensional, the closed
  ball of radius K is compact. `ContDiff` on that compact convex ball gives sup and Lipschitz constants.
  These become `M t^{-β}` and `Q t^{-β}`, which feed the previously audited `exists_shortTime_weightedForce`.
  `t^{-β}` is evaluated only for t ∈ (0, T]; the face t = 0 is handled by the audited extension.
- **Force at the fixed point.** The main proof derives `t^{-b} f = raw force(JC, JR)` from
  `N = t^{b-β} · poly(scaled data, weighted z)` and the scaling identity. The `rpow` sums use
  `Real.rpow_add` with t > 0 only.
- **Positive slab through the two projections** (`shortTime_classical_pair`). It packs `F = (f, g)` into
  the product, and `map_roughFlatJetDuhamel_shortTime_value` projects the values. Derivatives project by
  uniqueness of `fderiv` (`shortTime_jet_project`). The audited product regularity lemma then applies, and
  `isClassicalSolOn_shortTime_map_flat` reads off the two equations. The universe concern of the first
  audit (note A3) is resolved: `ShortTimeData 𝔤 V` and `OneFormVal 𝔤 × V` both live in `Type (max u v)`.
- **Flat restart.** This is a `C(Torus2, E)`-valued path derivative obtained from pointwise derivatives
  through the fundamental theorem of calculus (`shortTime_pathDeriv_of_eval`), followed by the library
  `flatHeatEvolution_duhamel`. All integrands are continuous, so the integrals are genuine, not junk.
- **Junk values.**
  - No `deriv` or `derivWithin` is used; everything is `HasDerivAt` or `HasFDerivAt`.
  - No real `iSup`.
  - ENNReal suprema are converted with `ofReal_le_iff_le_toReal` under proven `≠ ⊤`, so there is no
    `toReal ⊤`.
  - No `⊤ * 0`.
  - `rpow` appears only at t > 0, or with nonnegative exponents in `rpow_le_one` and `rpow_nonneg`.
- **Vacuity and unused hypotheses.** The theorem's hypotheses are the reviewed ones. All of them are used
  except the trace parts of `hL` and `hLreg`, which this lemma does not need (only `.1.1`, smoothness, is
  used). That is harmless: the statement is fixed, and the assembly uses the full hypotheses.

## 5. Remaining statement and composition

- `exists_shortTime_deterministicFiniteJets` in `report-J9b.md` is verbatim the statement the first
  audit passed as READY.
- I wrote my own assembly scratch. It imports the delivered module and `SystemRestriction`, and takes
  only the remaining statement with a `sorry` body. It proves the exact conclusion of
  `exists_deterministicSystemSol_short_of_linearHiggs_finite`, with the statement copied from
  `scan25/E/review/Reviewed.lean`.
- The assembly uses:
  - the delivered theorem;
  - `roughFlatJetDuhamel_shortTime_zeroTraces` (for both `C` and `R`);
  - `isDeterministicSystemSol_shortTime_of_flat`;
  - the horizon restrictions `isDeterministicBackground_mono_horizon`,
    `isCovHeatPropagation_mono_horizon`, `deterministicContinuityNorm_mono_horizon` and
    `isDeterministicSystemSol_mono_horizon`.
- So the worker's claim is correct.

## Notes (none blocks)

1. **Live file changed after the snapshot.** The live `SystemShortTimeRegularity.lean` was edited after
   the snapshot: it now has 425 lines (80 lines added, none removed), modified 14:21. This audit covers
   only the 345-line snapshot. The added lines need their own audit before landing.
2. **Possibly stale build.** The `.olean` of `SystemShortTimeRegularity` (13:59) is older than the
   snapshot (14:18). I elaborated both snapshot copies directly, and both are clean. The landing build
   should still rebuild from the final sources.
3. **Earlier notes still stand.** Notes A1 (unused `hR` in `exists_shortTime_terminalJet_le_of_halfWindow`)
   and A2 (the duplicated private weak-trace helper) of the first audit still apply, unchanged.
4. **Unused trace hypotheses.** `exists_shortTime_deterministicFlatCorrections` uses only the smoothness
   parts of `hL` and `hLreg`. Since the statement is the reviewed one, nothing needs to change.

Scratch files (`jobs/audit-J9b-scratch/`) have been deleted.

---

# Audit W28-J9 final delivery (issue #103, §5 short-time construction, TeX L6921)

Auditor: independent Claude (Opus 5.5) subagent. I did not write the audited code, and I edited nothing in the repository.

Objects:
- `jobs/snap-W29c/SystemShortTimeRegularity.lean`: 1400 lines, delta +1058/−3 against `snap-W29b`.
- `jobs/snap-W29c/SystemShortTimeForcing.lean`: new, 549 lines.
- `jobs/snap-W29c/SystemShortTime.lean`: unchanged.

The live copies in `mathlib_project/YangMillsGlobal/Deterministic/` are byte-identical to the snapshots (`cmp`). `SystemShortTime.lean` is byte-identical to `snap-W29b`.

**Verdict: PASS WITH NOTES.** Notes N1–N4 below need no change to the delta. N1 (the import clash) must be resolved before the next step imports both modules.

## Checks run

| Check | Result |
|---|---|
| `exists_deterministicSystemSol_short_of_linearHiggs_finite` against `scan25/E/review/Reviewed.lean`, whitespace-normalized | identical, docstring included |
| `exists_shortTime_deterministicFiniteJets` against `jobs/J9-remaining.md`, whitespace-normalized | identical |
| Exact-type `example`s of both, restated verbatim and closed by the delivered theorems | elaborate |
| `exists_shortTime_systemGradientForce_le` against the reviewed `exists_shortTime_systemGradientForce_le_statement` (scan29/G) | same binders, same order, same body. The reviewed form is the curried `Prop`. Scratch checks passed both ways: delivered theorem ⇒ reviewed `Prop`, and reviewed `Prop` ⇒ delivered type. Only the docstrings differ. |
| The reviewed consumption check (`h4b` ⇒ both finite norms via `exists_shortTime_finiteJets_of_systemGradientForce`), copied verbatim | elaborates, so the bound supplies exactly what the half-window lemma consumes |
| Previously audited text: `diff` of `snap-W29b` lines 27–342 against `snap-W29c` lines 40–355 | identical |
| Meaning of `∞` in the old `isClassicalSolOn_shortTime_of_roughFlatJetDuhamel` after the new `open scoped ENNReal` | unchanged. An exact-type `example` with `((⊤ : ℕ∞) : WithTop ℕ∞)` written out elaborates. |
| Forbidden tokens, `set_option` | none. The only match is the word "constant" in a docstring at L660. |
| `python3 scripts/lint_forbidden.py` | `FORBIDDEN-LINT OK (816 files)` |
| `python3 scripts/check_lean_modules.py --files <Regularity> <Forcing>` | `PASS (2 Lean files, 0 comparator configurations)` |
| Line length in Unicode code points | maximum 99 (Regularity) and 100 (Forcing), 99 (ShortTime) |
| File length | 1400, 549 and 1229 lines, all under 1500 |
| Transitive project import closure of `SystemShortTimeForcing` (394 modules) against every manifest anchor mentioning `DRAFT_SORRY` and its provider | no hits. Closure includes no `Paracontrolled*` module and not `SystemExistence`. |
| `lake env lean` on scratch copies of both snapshots | exit 0, no output (no warnings) |
| Sanity check that the copies are really elaborated | an injected `exact rfl` in a proof body is reported |
| `#print axioms` | see below |

The two-way check for the forcing bound uses `fun {_κ _T} hκ … {_B₀ …} hB …`, because the reviewed `Prop` has implicit binders in the middle.

`#print axioms`: every one of the following 26 declarations depends only on `[propext, Classical.choice, Quot.sound]`.
- **Regularity theorems:** `shortTime_halfWindow_restart`, `shortTime_forcePolynomials_first_le`, `exists_shortTime_terminalPartials_le_of_flat`, `shortTime_finiteJets_of_terminalCovGradient`, `isClassicalSolOn_shortTime_normalizedCovD_flat`, `shortTime_covariantSystem_slab`, `shortTime_classicalFlat_pi_prod`, `shortTime_norm_covLapZerothOrder_le`, `shortTime_le_terminal_inverseScale`, `exists_shortTime_backgroundProfiles`, `shortTime_covD_le_of_weightedFirst`, `shortTime_weightedForceJet_le_of_continuityNorm`, `shortTime_norm_covD_curvaturePotential_le`, `shortTime_normalizedFlatForce_le`, `shortTime_systemGradient_classical`, `exists_shortTime_finiteJets_of_systemGradientForce`, `exists_shortTime_systemGradient_first_le`.
- **Regularity definitions:** `shortTime_systemGradient`, `shortTime_systemGradientForce`.
- **Local instances:** `shortTimeOneFormEndNorm`, `shortTimeOneFormEndSpace`, `shortTimeForcingEndNorm`, `shortTimeForcingEndSpace`.
- **Forcing theorems:** `exists_shortTime_systemGradientForce_le`, `exists_shortTime_deterministicFiniteJets`, `exists_deterministicSystemSol_short_of_linearHiggs_finite`.

The private helpers enter these closures transitively.

## 1. Statement fidelity

- Both fixed statements match their reviewed texts exactly (§ Checks).
- The forcing bound is the reviewed `_statement` uncurried. Its hypotheses are only:
  - the background `IsDeterministicBackground`;
  - the solution `IsDeterministicSystemSol`;
  - `0 ≤ M`;
  - a uniform first-jet bound: `‖C‖`, `t^{κ/2}‖H‖`, and the terminal-normalized gradient at time `t`.
- None of these hypotheses is a proof step of the forcing estimate. The first-jet bound is produced inside the proof chain by `exists_shortTime_systemGradient_first_le` from the fixed-point bound `hFirst` and the two finite linear norms, so it can be satisfied.

## 2. The three removed lines

They are:
1. the plain `import …Heat.PositiveTimeEvolution` (now a `public import`);
2. `open scoped ContDiff Topology` (now also opens `ENNReal`);
3. the old `end YangMillsGlobal.Proofs` (moved to the new end of file).

No previously audited declaration changed (§ Checks). The `ENNReal` scope does not change the old `∞` notation, which was checked by elaboration.

## 3. Rules

- No forbidden constructs.
- Module form is correct (`module`, `public import`/`import`, `public section`, `@[expose]` on the two new public defs).
- Line and file lengths are within the limits.
- There is no transitive import of a `DRAFT_SORRY` anchor or provider.
- New public declarations have distinct names: each name occurs once in `YangMillsGlobal/`. All new public theorems and defs carry "Internal (L…)" docstrings, with these exceptions:
  - `exists_deterministicSystemSol_short_of_linearHiggs_finite` keeps the reviewed "OPTIONAL simplification of …" docstring verbatim (N3).
  - The four local instances have no docstring.
- Local instances: `noncomputable local instance`, so the attribute is section-local and nothing is registered globally. The constants are public (not `private`). Each is literally `ContinuousLinearMap.toNormedAddCommGroup/toNormedSpace (σ₁₂ := RingHom.id ℝ)`, the same term as the global instance. There is no diamond risk; unfolding the `@[expose]` force def may show the local constant name, which is defeq by delta.

## 4. Soundness

**Commuted equation for `H = L + Lreg + R`.**
- `shortTime_covariantSystem_slab` turns `IsDeterministicSystemSol` for an arbitrary `H` into covariant-Laplacian form on closed slabs `[a, b] ⊂ (0, T]`. It uses `isDeterministicSystemSol_iff_isExpanded` and moves `curvatureHeatPotential` from `covLapCurv` into the connection forcing `G`. It also proves both forcings are `C^∞` up to the closed faces.
- `isClassicalSolOn_shortTime_normalizedCovD_flat` commutes one `covD_j` through `∂_t − covLap − G` using the landed `hasDerivAt_covD_forced_heat_of_isYMFlowOn`. It then rewrites the covariant Laplacian as `flatLap` plus:
  - first-order terms acting on flat partials of the normalized field;
  - a zeroth-order term;
  - `q • covD_j G`;
  - the curvature contraction with row `F_{j·}`.
- The structural hypothesis `hact` is discharged by `oneFormAct_bracket` and `S.ρStar_act`. `shortTime_systemGradientForce` is exactly this right-hand side, and `shortTime_systemGradient_classical` proves the coupled product equation on `[t/2, t]`.
- In `exists_shortTime_deterministicFiniteJets` this is applied with `H := L + Lreg + R` straight from `hSol`, so the total field is used, as in the J9c plan.

**Forcing envelope.**
- With `P = t^{−κ/2}` and `Q = t^{−1/2}`, the side conditions `Q·t^{1/2} = 1`, `(PQ)·t^{(1+κ)/2} = 1`, `1 ≤ P` and `P² ≤ Q` are derived from `0 < t ≤ 1` and `κ < 1/2`.
- Values at `s ∈ [t/2, t]` move to terminal scales through `shortTime_le_terminal_inverseScale`, at the cost of a factor `2^d ≤ 4`. This gives `|B| ≲ P`, `|div B| ≲ P²`, `|F_B| ≲ PQ`, `|∇F_B| ≲ PQ²`, `|C| ≲ 1`, `|H| ≲ P`, `|∇C| ≲ Q` and `|∇H| ≲ PQ`.
- Second covariant words are bounded by `M³Q(J+Q)` for C and `M³PQ(J+Q)` for H (`shortTime_forcing_secondWord_le`), where `J` is the max of the value and the flat partials of the normalized gradient.
- The landed `exists_deterministicForces_jetSize_le` and `shortTime_forcePolynomials_first_le` give `‖∇N_C‖ ≲ Q·A` and `‖∇N_H‖ ≲ PQ·A`, with `A = P²J + Q²`. The curvature potential gives `≲ PQ² ≤ Q·A`.
- After normalization by `t^{1/2}` and `t^{(1+κ)/2}`, every term is `≲ A`. The term-by-term bounds are:
  - first order: `2M²P²J`;
  - zeroth order: `(M³+2M⁵)P² ≤ ·Q²`;
  - curvature contraction: `M³Q²`.
- The final `ring` step turns `K(P²J + Q²)` into `K t^{−κ} J + K/t`. That is a `t^{−κ}` drift and a `t^{−1}` remainder, with `D = A = K`.

**Half-window estimate.**
- `exists_shortTime_finiteJets_of_systemGradientForce` feeds a single product field `v` (both components) to `exists_shortTime_terminalPartials_le_of_flat` with `α = 1/2 − κ > 0`. Since `t^{α−1/2} = t^{−κ}`, this lemma yields one prefix `W` and one constant `K`, common to both components.
- The left value bound `‖v t (t/2)‖ ≤ 4M` follows from `hFirst` at `s = t/2`.
- The restart `shortTime_halfWindow_restart` shifts `[t/2, t]` to `[0, t/2]` and uses the previously audited `shortTime_flatDuhamel_of_classical` and `exists_shortTime_terminalJet_le_of_halfWindow`.
- `shortTime_finiteJets_of_terminalCovGradient` turns the terminal flat partials into second covariant words (`t^{(2+a)/2}`-weighted, bounded by `K + LM`). The landed `deterministicContinuityNorm_compare_pointwise_jets` (`norm ≤ 4·sup`) then gives `< ⊤` for C (`a = 0`) and H (`a = κ`) on the same `W`.

**Final assembly.**
- `exists_shortTime_deterministicFlatCorrections` and `isDeterministicSystemSol_shortTime_of_flat` (both previously audited) give the system solution on `U`.
- `roughFlatJetDuhamel_shortTime_zeroTraces` supplies the traces:
  - `C 0 = 0` from `hTC.1`;
  - the uniform zero trace of `C` from `hTC.2.1`;
  - the weak zero trace of `R` from `hTR.2.2`, so `H` has weak trace `H₀` through the flat lemma.
- Horizon monotonicity restricts the background, the propagations and their finite norms to `U`, and `isDeterministicSystemSol_mono_horizon` restricts the solution to `W ≤ U`.
- The returned `C` and `H = L + Lreg + R` are the let-bound fixed-point fields.

**Junk values.**
- `toReal` is applied only to `ENNReal` quantities proved `≠ ⊤` (background sups via `hB.2.1` and `hB.2.2`, and `hLfin`, `hLregfin`, `hFin`).
- `4 * P < ⊤` via `ENNReal.mul_lt_top`. No `⊤ * 0` arises.
- Every `rpow` has a base `t > 0` or `s ≥ t/2 > 0`.
- No integral needs integrability beyond the audited Duhamel lemma.
- `torusPartial`/`deriv` totalization: the force def is only consumed where `v` is `C^∞` on the closed window, and the classical lemma proves it equals the true derivative there.
- The real `⨆ i : Fin 2` is bounded (`Finite.bddAbove_range`).
- `A / t` is only used with `t > 0`.

**Vacuity and unused hypotheses.**
- All hypotheses of the delivered theorems are used, and copy elaboration shows no linter warnings.
- `exists_shortTime_deterministicFiniteJets` has no `b < 1` hypothesis (as in the READY text). None is needed because `hSol` and `hFirst` carry the information.
- The private helper hypotheses (`Q t^{1/2} = 1`, and so on) are jointly satisfiable and discharged in the caller.

## 5. Import fact for the next step (the exact result)

The scratch file had two lines:
```
import YangMillsGlobal.Deterministic.SystemExistence
import YangMillsGlobal.Deterministic.SystemShortTimeForcing
```
`nice -n 5 lake env lean` exited with code 1 and this message:
```
ImportBoth.lean:1:0: error: import YangMillsGlobal.Deterministic.ConnectionCorrectionJets failed,
environment already contains 'YangMillsGlobal.deterministicForceJetSize.eq_1' from
YangMillsGlobal.Deterministic.SystemExistence
```

Cause, from the sources:
- `deterministicForceJetSize` is defined only in `Deterministic/ConnectionCorrection.lean:511`.
- Two modules realize its equation lemma `eq_1` independently:
  - `Deterministic/ConnectionCorrectionJets.lean`, via `simp [deterministicForceJetSize, …]` at L186 and L193 (private `forceJetSize_zero`/`_one`);
  - `Deterministic/SystemExistence.lean`, via `simpa [deterministicForceJetSize, …]` at L75 and L79, and `unfold jet deterministicForceJetSize` at L119.
- Neither module imports the other. The closure of `SystemExistence` does not contain `ConnectionCorrectionJets`, while the closure of `SystemShortTimeForcing` does (directly, and through `SystemShortTimeRegularity`).

Notes on the result:
- The `SystemExistence` olean (13:07) is older than the rebuilt `ConnectionCorrection` and `SystemNormTransfer` oleans. The clash itself, however, follows from the sources above, so I expect it to persist after a fresh build of `SystemExistence`.
- This is only the first clash reported. Equation lemmas of other definitions unfolded in both closures (for example `covariantDerivativeWords` and `covariantDerivativeWord`, from the same `simp` sets) may clash as well once this one is fixed.
- Likely remedies, for the orchestrator to choose:
  - make `SystemExistence` import `ConnectionCorrectionJets`, so it reuses the imported `eq_1`;
  - or replace the three unfoldings in `SystemExistence` by `change`/`show` or by public jet-size lemmas;
  - or place the consumer's assembly in a module that imports `ConnectionCorrectionJets` before anything that realizes the lemma. This option is fragile.
- The delta itself does not cause the clash: both new files import `ConnectionCorrectionJets` before unfolding.

## Notes

- **N1 (blocking for the next step, not for this delta).** The import clash in §5.
- **N2 (landing dependency).** `SystemShortTimeForcing` uses `isCovHeatPropagation_mono_horizon`. That lemma exists only in the uncommitted working-tree change to the tracked `Deterministic/SystemRestriction.lean` (+21 lines, docstrings "NEW (gap G2 …)"), so that change must land together with this delivery. `SystemShortTime*` and `SystemExistence` are untracked.
- **N3 (docstring).** `exists_deterministicSystemSol_short_of_linearHiggs_finite` keeps the reviewed docstring "OPTIONAL simplification of …" instead of an "Internal (L…)" label. That is faithful to the review, but the orchestrator may want to relabel it when it lands, since it is an internal statement, not a source result. The forcing theorem's docstring cites L6856–6872 and L6890–6921 instead of the reviewed "(L6921)". The statement is unaffected.
- **N4 (cosmetic).** The local-instance constants in both files are public (not `private`) and undocumented. Their attributes are local and the terms equal the global instances, so this is harmless.

## Procedural notes

- I ran only `nice -n 5 lake env lean` on scratch files, one at a time, plus the two read-only `python3 scripts/…` checkers.
- One whitespace-comparison helper briefly wrote `/tmp/x1` and removed it at once. I also appended one probe to a scratch file with a shell heredoc. Both were outside the repository.
- The scratch directory `jobs/audit-J9c-scratch/` has been deleted.
- No repository file was touched.

---

# Audit W29-J15 (issue #103): `deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace`

Auditor: independent Claude subagent (Opus 5.5). The auditor did not write this code and edited nothing in the repository.

Object: the snapshot of `SystemEstimates.lean` (1410 lines). It is byte-identical to the live `mathlib_project/YangMillsGlobal/Deterministic/SystemEstimates.lean`. The olean was built at 15:04, the same time as the source file.

Reviewed statement: the S29-G review file `Reviewed.lean` L131–141, `deterministicHiggs_affineRemainder_uniformZero_statement`. Review step 8 is in `review.md` L87–93 in the same folder.

## Verdict: PASS WITH NOTES

## Checks

1. **Pure append: PASS.** `diff` against `origin/main` gives a single hunk, `1344a1345,1406`, with 62 added lines and no deletions or changes. The theorem sits before `end YangMillsGlobal.Proofs` / `end`. The imports are unchanged.
2. **Statement equality: PASS.** I compared the reviewed body (L132–141) with the snapshot binder block (L1349–1358, `:= by` stripped) after collapsing whitespace. `cmp` reports them identical. In a scratch file I restated the reviewed body as a `Prop`. Both `example … := deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace S` and an `unfold`+`exact` variant elaborated with exit 0 and no diagnostics.
3. **Frozen conclusion: PASS.** `HasUniformZeroInitialTrace` resolves to the frozen `YangMillsGlobal.HasUniformZeroInitialTrace` (`Frozen/Section5/HasUniformZeroInitialTrace.lean`, anchor `HasUniformZeroInitialTrace_v1`). An `rfl` check showed the conclusion is definitionally `Tendsto (fun t => ⨆ x, ‖higgsRemainder H L Lreg t x‖ₑ) (𝓝[Ioc 0 T] 0) (𝓝 0)`. This is an ENNReal `iSup` of `‖·‖ₑ`, not a real `iSup`. Here `higgsRemainder H L Lreg = regularHiggs H L - Lreg = H - L - Lreg` (`Deterministic/System.lean` L94, L120).
4. **Forbidden constructs and format: PASS.**
   - The new block contains no forbidden tokens. The file contains no `set_option`.
   - The longest line is 100 Unicode characters in the file and 98 in the new block (counted with Python).
   - The file has 1410 of the 1500 allowed lines.
   - `python3 scripts/lint_forbidden.py` printed `FORBIDDEN-LINT OK (816 files)`.
   - `python3 scripts/check_lean_modules.py --files …SystemEstimates.lean` printed `PASS`.
5. **No DRAFT_SORRY import: PASS.** The imports are unchanged from `main`. None of them is one of the 7 DRAFT_SORRY anchors or their provider modules: Main/GlobalSoft, GlobalHard, Section5 Existence/Uniqueness, and the three Section8 Paracontrolled anchors. The axiom output confirms there is no `sorryAx`.
6. **Axioms: PASS.** `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
7. **Soundness: PASS.** The proof replays the chain of `exists_regularHiggsContinuityNorm_le` (L573–604) step for step:
   - It uses the same helpers: `isDeterministicSystemSol_iff_isExpanded`, `forcedHiggs_sub_propagation` twice, `weakTrace_higgs_sub` twice with `weakTrace_of_higgsPropagation`, `deterministicJet_le_of_continuityNorm_ne_top`, `exists_higgsForce_size_le`, `le_rpow_unweight`, `exists_deterministicForcedHiggs_uniformDecay_of_weakZero` with `β = (1+κ)/2`, and `uniformZeroTrace_of_higgsDecay`.
   - The only real change is that the size bound is stated directly for `higgsRemainder` (`change ‖H t x - L t x - Lreg t x‖ ≤ _`), with `D := P + max K 0 + max Kreg 0` given inline.
   - **Finiteness before `toReal`:** `M` and `P` are `.toReal` of the two norms. They enter only through `deterministicJet_le_of_continuityNorm_ne_top`, which is fed `hM.ne` and `hP.ne`. Their nonnegativity comes from `ENNReal.toReal_nonneg`, which is only used for `0 ≤ ·`.
   - **No junk values:** `rpow` is only taken at `t ∈ Ioc 0 T`, so `t > 0`. There is no `⊤ * 0`, no real `iSup` and no integral. The decay exponent `min (1/2 − κ) (1 − (1+κ)/2)` is positive by `linarith` from `κ < 1/2`.
   - **Every hypothesis is used:**
     - `hκ`, `hκ'`, `hT`, `hT₁`.
     - `hB`, both as `hB.1.2.1` and directly in the decay lemma.
     - `hSol`, through the expanded form `hC`, `hH` and `hHtrace`.
     - `hL`, through `.1`, `.2.2` and the trace.
     - `hLreg`, likewise.
     - `hM` and `hP`.
   - No split hypothesis and no `N_L < ⊤` appear, which matches review step 8.

## Findings (notes, none blocking)

1. **Duplication.** The new theorem duplicates L573–604 of `exists_regularHiggsContinuityNorm_le` instead of being consumed by it. That theorem still carries its own copy of the chain. This is harmless, but a later cleanup could have the older proof call the new public theorem (about 25 lines saved).
2. **Wrong path in the brief.** The brief gives the reviewed files as `…/jobs/scan29/G/review/…`. The actual location is `…/scratchpad/scan29/G/review/` (no `jobs/`). The content audited is the file at the actual location.
3. **Docstring citations not checked.** The docstring cites L6921 and L7054–7057 and labels the theorem "Internal". It is correctly presented as an internal helper, not as a source result. I did not re-check the citation against the `.tex`, since it is not part of this audit's scope.

## Commands run

- `git show origin/main:…/SystemEstimates.lean`, `diff`, `cmp`, Python Unicode line-length count.
- `python3 scripts/lint_forbidden.py` and `python3 scripts/check_lean_modules.py --files …`.
- One Lean process: `nice -n 5 lake env lean <scratch>/audit-J15-scratch/ExactType.lean`, exit 0.

All scratch files, including the scratch directory, have been deleted. The repository's `git status` is unchanged from the start of the session.

---

# Audit W29-J16 (issue #103): provider of `exists_deterministicSystemSol_with_estimates_v1`

Auditor: independent Claude subagent (Opus 5.5). I did not write the audited code and edited
nothing in the repository. The scratch files lived under `jobs/audit-J16-scratch/` and have
been deleted. `git status` shows the same 25 entries before and after.

Object: `jobs/snap-W29d/Provider-DeterministicSystemExistence.lean` (236 lines). It is
byte-identical to the live `mathlib_project/YangMillsGlobal/Proofs/Section5/DeterministicSystemExistence.lean`
(`diff`). The live `SystemEstimates.lean` is byte-identical to `snap-W29d/SystemEstimates.lean`.
All oleans used are newer than their sources (provider olean 15:09:53, source 15:09:38).

## Verdict: PASS WITH NOTES

The provider proves the frozen statement exactly. The assembly is sound. It adds no hypothesis
and has no junk-value or vacuity loophole. Its axioms are standard. The notes concern landing
order and record-keeping. None requires a change to the provider.

## 1. Statement equality: PASS

- **Text.** Frozen L47–74 compared mechanically with provider L145–172 (`:= by` reduced to `:=`):
  `diff` reports them identical. The `open` lines, the `variable` block and the 20 `public import`
  lines are identical too.
- **`example`.** A non-module scratch file imports only the provider. It restates frozen L47–74
  verbatim, mechanically diffed against the frozen text, under the frozen `open`/`variable`
  context in `namespace YangMillsGlobal`. It is closed by
  `with_reducible exact Proofs.Section5.exists_deterministicSystemSol_with_estimates S`. The run
  exited 0 with no diagnostics.
- **`Expr`.** A second scratch file imports the frozen anchor and compares the two constants'
  `ConstantInfo.type` with `==`. The result is `true`, with the same level parameters
  `[u_1, u_2]`. This rules out any difference in name resolution between the namespaces
  `YangMillsGlobal` and `YangMillsGlobal.Proofs.Section5`.

## 2. Quarantine and checks: PASS

- The only importer of the provider is the frozen anchor (`Frozen/Section5/DeterministicSystemExistence.lean:26`).
- No other file mentions `Proofs.Section5.exists_deterministicSystemSol_with_estimates`.
- The provider imports nothing from the anchor.
- I enumerated the 7 DRAFT_SORRY anchors in `frozen-anchors.json`: Main/GlobalSoft, Main/GlobalHard,
  Section5 Existence, Section5 Uniqueness, Section8 ParacontrolledStructureLocalized,
  Section8 ParacontrolledStructure and Section8 ParacontrolledEstimate. In a scratch run that
  imports only the provider, `env.header.moduleNames` (5549 modules) contains none of these
  anchors and none of their other 6 provider modules.
- These checks ran from `mathlib_project/`, with exit codes captured directly:
  - `python3 scripts/check_frozen_anchors.py --root . --manifest frozen-anchors.json`:
    `FROZEN-ANCHOR GUARD OK`, exit 0.
  - `python3 scripts/lint_forbidden.py .`: `FORBIDDEN-LINT OK (816 files)`, exit 0.
  - `python3 scripts/check_lean_modules.py --files YangMillsGlobal/Proofs/Section5/DeterministicSystemExistence.lean`:
    `PASS`, exit 0.
- **Module form.** The file starts with `module`, then `public import` of the 20 frozen
  interface modules, plain `import` of the 8 proof modules, and `public section`. It has 236 lines.
  A token grep finds no `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `opaque`,
  `unsafe`, `implemented_by` or `extern`.

## 3. Soundness of the assembly

### 3a. Constants and quantifier order: PASS

- **C₀.** `filter_upwards` combines three `atTop` sets:
  - the bootstrap (`eventually_exists_deterministicSystem_bootstrap_prefix`);
  - the energy lift (`eventually_exists_deterministicSystem_energy_le_of_small`);
  - `0 ≤ C₀`.

  The energy lift gives `E, Ken`, which depend on `C₀` only.
- **ϰ.** `filter_upwards` uses the private parameter-range lemma
  (`0<κ<1/2`, `1≤r`, `1/r<κ/2`). This is true for `kappaOf ϰ = ϰ^64` and `rOf ϰ = ϰ^(−128)`
  with `0<ϰ<1/2`, where `1/r = κ²`.
- **c₁ and K.** The bootstrap at `(κ, r, E)` gives `c₁ ∈ Ioc 0 1` and `Kb > 0`. The provider sets
  `K := max Kb Ken > 0`.
- **Order.** `T, B₀, B, H₀, Hrough₀, h₀` are introduced only after `c₁` and `K` are fixed.
  So `c₁` and `K` depend on `(C₀, ϰ)` only, never on the horizon, background or data, as the
  frozen order requires.
- **Unused constants.** The rough and regular linear constants `Krough` and `Kreg` serve only to
  prove finiteness. They never enter `K`.

### 3b. The constructed pair: PASS

1. **Rough propagation.** The finite smallness gives `R < ⊤` and a rough propagation `L` (helper 2).
2. **Regular propagation.** `exists_regularLinearHiggs_with_covHeatPropagation` gives `Lreg` for
   `H₀ − Hrough₀`, from `hSplit.1` and `hSplit.2.1`.
3. **Finite norms.** Both continuity norms are finite, by the two linear transfer lemmas and
   `deterministicBackground_losses_lt_top`.
4. **Short time.** `exists_deterministicSystemSol_short_of_linearHiggs_finite` supplies the short
   prefix.
5. **Uniform bound.** The bootstrap at `t = U`, combined with the private uniform budget (helper 3),
   gives a single finite bound for every finite-norm prefix `U ∈ Ioc 0 T`. The budget needs
   nonnegative exponents: `1/2 − 2/r ≥ 0` (from `1/r ≤ κ/2 < 1/4`), `1/2 − κ > 0` and `κ/2 − 1/r ≥ 0`.
   Its finiteness comes from `deterministicSystem_estimate_rhs_lt_top`.
6. **Continuation.** `exists_deterministicSystemSol_of_prefix_jet_bound` yields
   `IsDeterministicSystemSol S T B C H H₀` on the full `[0,T]`, together with `C 0 = 0`
   and `M_T + P_T ≤ Mb < ⊤`.

- **Contents of `IsDeterministicSystemSol`.** This is the frozen predicate: `0<T`, the two
  classical equations on `Ioc 0 T`, `HasUniformZeroInitialTrace T C`, and
  `HasWeakInitialTrace T H H₀`. So both the uniform zero trace of `C` and the weak trace of `H`
  to `H₀` are part of the delivered conjunct.
- **Little 𝒞^{−κ} trace.** `deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace` is
  applied to the final pair, with the finite `M_T, P_T`. It feeds
  `exists_deterministicHiggs_contNegHolderOn_of_linearTraces` (with `Hreg₀ := H₀ − Hrough₀` and
  `hSplit.2.1`). That lemma returns exactly the frozen conjunct
  `∃ Hdist, IsContNegHolderOn (−κ) (Icc 0 T) Hdist ∧ Hdist 0 = H₀ ∧ ∀ t ∈ Ioc 0 T, IsRepresentedBy (Hdist t) (H t)`.

### 3c. The three estimates: PASS

- **Estimates 1 and 2.** The bootstrap at `U = T`, `t = T` gives `h1`, `h2` with constant `Kb`. Its
  right-hand sides are literally the frozen ones: the same `gronwallPertLoss S C₀ T B 10`,
  `curvNorm S B F 0 T 1`, `A` and `R`, and the weights at `t = T`. `gcongr` then raises
  `ofReal Kb` to `ofReal (max Kb Ken)`.
- **Estimate 3 (energy).** The bootstrap's third conjunct at `t = T` is exactly the energy
  lift's margin hypothesis `ofReal E * (q + q²) * gronwallFactor C₀ F 0 T ≤ 1/2`, with
  `q = ofReal √T * M_T` and the same `E`. The energy lift returns
  `higgsCurrentForceNorm S T B C H < ⊤` together with the frozen bound with constant `Ken`.
- **Not vacuous through `⊤`.** The provider discards the first conjunct (`obtain ⟨-, hEnergyT⟩`),
  because the frozen statement does not ask for it. It is nevertheless proved for this pair, by
  the same call. I checked in Lean (scratch `example`, exit 0) that this conjunct and
  `deterministicBackground_losses_lt_top` together give
  `ofReal K * gronwallFactor C₀ F 0 T * (1 + curvNorm S B F 0 T 0) * higgsCurrentForceNorm S T B C H < ⊤`.
  The proof uses `gronwallFactor ≤ gronwallPertLoss · 0 < ⊤`. So the right side of the energy
  estimate is finite for the constructed pair and the estimate is not vacuous.
- **Finiteness of 1 and 2.** The right sides of estimates 1 and 2 are finite by
  `deterministicSystem_estimate_rhs_lt_top`.

### 3d. Rough data, no limiting argument: PASS

`IsHiggsDataSplit` = `MemLp h₀ r ∧ IsRepresentedBy (H₀ − Hrough₀) h₀ ∧ IsDistribution Hrough₀`.
- None of the inputs assumes smooth data. The regular propagation is built directly from Lʳ data.
- The rough propagation is extracted from the finiteness of the `⨅` defining `covHolderNorm`. The
  provider uses `iInf_lt_top` twice; the extracted `L` need not attain the infimum.
- The bootstrap and the linear transfers accept an arbitrary propagation and bound it by the
  infimum `R` itself.
- The frozen conclusion asks for existence and estimates only.

So the route discharges the "standard limiting argument" of L6742 (F-§5) honestly, as a proof,
not as a hypothesis. This agrees with review §1.

### 3e. Junk values: PASS

- **`⊤ * 0`.** In helper 2, `gronwallPertLoss ≥ 1` (by `one_le_gronwallFactor`, `0 ≤ C₀`) and
  `ofReal (T^((1−κ)/2)) ≠ 0` (`T>0`) exclude it, so `R < ⊤` really follows.
- **`M_T = ⊤` with zero data.** This could make the smallness `⊤ * 0 = 0`. It cannot arise under
  `IsDeterministicBackground`, because `deterministicBackground_losses_lt_top` makes all losses
  finite.
- **`toReal ⊤`.** The provider never applies `toReal`. Inputs that do so (bootstrap, step 8)
  first take finiteness, as audited in J15 and in the bootstrap audit.
- **Real `iSup`.** There is none in the provider. `HasUniformZeroInitialTrace` uses the
  ENNReal `⨆` of `‖·‖ₑ`.
- **Integrals.** The provider has none. The norms are `eLpNorm` of `ℝ≥0∞`-valued functions,
  with no Bochner junk. `HasWeakInitialTrace` integrals act on smooth slices.
- **`rpow` at 0.** Every `t ^ e` in the provider has `t ∈ Ioc 0 T` or `t = T > 0`.
- **Empty propagation class.** It would give `covHolderNorm = ⊤`. Then smallness `= ⊤`
  (loss `≥ 1`, weight `> 0`), so the hypothesis `≤ ofReal c₁` excludes the case. The source
  presupposes `‖Hrough₀‖_{𝒞^{−κ}} < ∞` anyway. This is honest, not vacuous.

### 3f. Unused frozen hypotheses: PASS (honest)

- **Used:** `0 < T`, `T ≤ 1`, `IsDeterministicBackground` (which is the only place `B₀`
  enters), the smallness, `hSplit.1` and `hSplit.2.1`.
- **Unused: `hSplit.2.2 : IsDistribution Hrough₀`.** Neither the provider nor its consumers of
  `hSplit` read it; a grep of bootstrap, estimates and trace lemma finds only `.1`/`.2.1`. This is
  honest. The finite smallness yields a propagation `L`, and `IsPropagationFrom` contains a little
  𝒞^{−κ} path `w` with `w 0 = Hrough₀`, so the condition is implied. It is part of the approved
  data predicate (A-027), and an unused hypothesis only makes the proved theorem stronger.
- **Unused input conclusions (not frozen hypotheses):**
  - the `negHolderSpace` membership output of `exists_regularLinearHiggs_with_covHeatPropagation`
    and its `IsRegularLinearHiggs` part;
  - the positivity of `Krough`, `Kreg` and `Ken`;
  - the energy lift's finiteness conjunct (see 3c).

  The worker's note on the negative-Hölder membership is correct and harmless.

## 4. Private helpers: PASS

All three helpers are `private` and labelled `Internal`, and none is the source result.
- `eventually_deterministicSystem_parameter_range` is a pure parameter fact.
- `exists_deterministicRoughPropagation_of_smallness` assumes only `0 ≤ C₀`, `0 < T` and the
  smallness itself.
- `exists_deterministicSystem_uniform_prefix_budget` assumes only `0 ≤ C₀`, `0 < T`, `κ < 1/2`,
  `1/r ≤ κ/2` and the smallness. All of these are discharged in the provider from the parameter
  range and the frozen hypotheses.

There is no hypothesis smuggling. The frozen theorem carries exactly the frozen binders (§1).

## 5. Axioms: PASS

`#print axioms` (scratch, provider import only) gives `[propext, Classical.choice, Quot.sound]` for:
- the provider theorem;
- `eventually_exists_deterministicSystem_bootstrap_prefix`;
- `eventually_exists_deterministicSystem_energy_le_of_small`;
- `exists_roughLinearHiggsContinuityNorm_le` and `exists_regularLinearHiggsContinuityNorm_le`;
- `exists_regularLinearHiggs_with_covHeatPropagation`;
- `deterministicBackground_losses_lt_top`;
- `exists_deterministicSystemSol_short_of_linearHiggs_finite`;
- `exists_deterministicSystemSol_of_prefix_jet_bound`;
- `deterministicHiggs_affineRemainder_hasUniformZeroInitialTrace`;
- `exists_deterministicHiggs_contNegHolderOn_of_linearTraces`;
- `deterministicSystem_estimate_rhs_lt_top`.

None of them uses `sorryAx`. I ran no `leanchecker`, as the brief requires.

## 6. Faithfulness to `prop:Sdet-higgsdet-estimates` (informational): no surprise

Against TeX L6726–6739:
- **Smallness.** `M_T(B,10)(T^{1/2−1/r}‖h₀‖_r + T^{(1−κ)/2}‖Hrough₀‖)` is the frozen
  `deterministicSmallness`.
- **Background.** The finiteness of M₀, M₁ (L6704) is in `IsDeterministicBackground`.
- **Estimate (L6733).** `max_{j≤2} ‖t^{j/2}∇^j S‖_∞` is `deterministicContinuityNorm … 0`.
- **Estimate (L6734).** `max_{j≤2} ‖t^{(j+κ)/2}∇^j h‖_∞` is `deterministicContinuityNorm … κ`,
  with `(1+‖F_B‖_{T,1})²` as the factor.
- **Estimate (L6735–6736).** `max_{j≤1}` of `L^∞_t L²_x` with weight `t^{j/2}` is
  `connectionEnergyNorm`. `L¹_tL²_x + ‖t^{1/2}·‖_{L²_{t,x}}` of the current is
  `higgsCurrentForceNorm`.
- **Additions recorded in R-041:**
  - the `𝒞^{−κ}` trace conjunct;
  - existence on `[0,T]` as a proved conclusion, with uniqueness in the companion anchor (already
    sealed on `origin/main`);
  - `C₀` read as "all sufficiently large";
  - `c₁ ∈ (0,1]` and `K > 0` depending only on `(C₀, ϰ)`.

  Each matches the recorded rulings.
- **F-§5.** Construction and continuation are now proof obligations discharged inside the
  provider. So F-§5 can move from OPEN to resolved once the seal lands.

## Notes (no provider change needed)

- **N1 (landing order).** The provider's import closure includes three modules not yet on
  `origin/main` (`60e98fd`): `Deterministic/SystemShortTime.lean`, `SystemShortTimeRegularity.lean`
  and `SystemShortTimeForcing.lean`. It also includes the 62-line J15 append to
  `SystemEstimates.lean`.
  - The short-time files are byte-identical to `snap-W29c`, which audit J9c passed with notes.
  - The append is byte-identical to `snap-W29d`, which audit J15 passed with notes.
  - The other inputs (Bootstrap, Existence, RegularLinearHiggs, InitialTrace, Restriction,
    FlatTrace, PositiveSlab) are byte-identical to `origin/main`.

  The seal must land these together with, or before, the provider, and the full gate must run on
  the combined state.
- **N2 (import clash resolved).** J9c's N1 and review gap 1 reported an
  `environment already contains 'deterministicForceJetSize.eq_1'` clash between `SystemExistence`
  and `SystemShortTime`. It does not recur: my scratch import of the provider (which imports both)
  elaborated cleanly, matching the worker's build. It was a stale-olean artifact.
- **N3 (environment).** The local checkout is behind `origin/main`. The local `frozen-anchors.json`
  predates the §5 uniqueness and §8 seals. `scripts/check_frozen_anchors.py`,
  `check_lean_modules.py` and `test_guards.py` carry the uncommitted J14 masker changes. The
  guard OK above was obtained with those working-tree scripts against the local manifest. The
  seal gate should be run in the warm verification checkout on current `origin/main` plus the
  delta.
- **N4 (record).** In PROGRESS, record the unused `IsDistribution Hrough₀` (implied by the
  propagation) and the discarded energy-finiteness conjunct. The latter is proved for the pair,
  just not exported by the frozen statement.
