# Proof audits, wave 48: #100 first wave and #97 wave 2

Plans: research scans with independent reviews (both READY WITH FIXES). Each worker job had one
independent Claude Opus 5.5 audit, read-only; no auditor wrote what it audited. The lead also
checked each job: targeted build, statement against the plan, `#print axioms`, plain
`lake env lean`.

At landing, the lead renamed `tau_smallness_candidate` to `tau_smallness_internal` (audit note).
After its audit, J194 aligned `capOf` with the plan vocabulary and renamed C8 to
`close_YM_connection_internal`.

## #100

J189 (#100 H1 + H10; Global/Admissibility.lean, now 495 lines): PASS WITH NOTES (Opus, static).
- H1 (`timeScale2_firstCrossing_internal`): the TeX first-crossing fact (L13284, L13292, L13297). It is bridged from the frozen dissipation form by `energy_identity`. Positivity comes from the quantitative threshold. The crossing is attained as the least element of a compact set equal to timeScale2, with t = 1 covered and no ⊤ hidden in `.toReal`.
- H10 (`ordinary_higgs_replacement_young_internal`): Young's inequality with conjugate exponents (γ+2)/b and (γ+2)/(γ+2−b), set up correctly (L13893–13904). `0 ≤ κ` is unused; harmless.
- The diff only adds declarations, plus four plain imports and wider file-level opens.
- `curvatureL2` does not clash with anything and matches the twoFormNorm convention.
- Hygiene is clean and imports are acyclic.
- Note: rebuild the importers (the sealed AdmissibleTimescale provider and others) at the gate.

J190 (#100 H11, H2, H3; Global/OrdinaryRestart.lean, MeasurableRestartState.lean, LifetimeBounds.lean): Opus static audit.
- H11 `condExp_signed_forecast_internal`: FAIL as first submitted, then fixed.
  - The defect: the binder `{m : MeasurableSpace Ω}` came after `[mΩ]`, so `MeasurableSet G` elaborated as m-measurable. The agreement event at TeX L13926 involves later random times, so the lemma would have been unusable there. The plan text had the same flaw.
  - The fix, applied by the worker and verified by the lead: `MeasurableSet[mΩ] G`, with the proof using `hY.indicator hG`. A consumer example checked.
  - Otherwise the statement is true; `condExp_mono` is applied to integrable `G.indicator Y` and `Z`.
- H2 `measurable_leastRestartIndex_internal` (L13671–13678): PASS WITH NOTES.
  - Measurability via `Nat.find` fibers. The junk value 0 occurs only on infinite inputs.
  - The glue lemma `restartIndex_rpow_eq_ofReal_internal` needs `0 ≤ a`, as stated.
- H3 `certifiedLifetime_attained_of_isClosed_internal` (L13452–13461): PASS. Uses csSup_mem_closure and closure_minimal.
- All changes are additions. Hygiene is clean and imports are acyclic. Downstream importers are rebuilt at the gate.

J193 (#100 C1; Global/OrdinarySmoothSmallness.lean, new, 92 lines): PASS WITH NOTES (Opus, static).
- The statement equals the plan. Part 1 is TeX L13305 (e:tau_smallness), with C chosen before the data. Part 2 is eventual in ϰ, with ε₁ uniform in the data.
- `.toReal` cannot hide ⊤: `min_timeScale_ne_top` excludes it. |log T| > 0, since T ≤ ε < 1.
- The proof is genuine:
  - part 1 is the square root of the landed `mul_integral_sq_iSup_norm_curvature_le_of_le_min_timeScale`;
  - part 2 is the landed `exists_lossFactor_le_rpow_neg` with α = δ_loss.
- Hygiene is clean and imports are acyclic.
- Notes:
  - the `_candidate` suffix was renamed to `_internal` at landing;
  - the T ≤ T₀ half of Assumption B follows from T ≤ ε, to be recorded at freeze time;
  - ε ≤ 10⁻¹⁰ is a mild restriction;
  - the root import was added at landing.

J194 (#100 H9 + C8; Global/Admissibility.lean, 495 → 946 lines): PASS WITH NOTES (Opus, static).
- The diff is additive only: four imports and `open scoped NNReal` (notation only, so no earlier meaning changes). H1 and H10 are untouched.
- H9 `ordinary_endpoint_scale_internal` matches the review's corrected statement token for token. It is true: with u = t/max(1,ε), both time scales are ≥ d·u¹⁰, and `.toReal` is justified by min_timeScale_ne_top. It faithfully abstracts TeX L13747–13769.
- `capOf` is identical to the plan vocabulary and is T^{(L)} of defn:L_admissible (L13387). It is never ⊤ and is nonnegative.
- C8 `close_YM_connection_internal` matches the plan apart from the rename, and implements reading A (one δ₀ before both conclusions). The smallness is necessary: without it a T² branch is a counterexample. The proof is genuine:
  - T > 0;
  - the T² branch is excluded via H1 with e = min ε 1;
  - the Higgs branch uses γ₀ < 5/2;
  - the inversion bound and the endpoint bound come from the curvature energy identity;
  - the proof uses |log T|, avoiding the TeX L14087 typo.
- Hygiene is clean and the imports are acyclic (none reaches an importer of Admissibility).
- Note: record the TeX L14087 typo (log|T| should be |log T|) in FINDINGS.


## #97

J192 (#97 G1; Prelim/CovariantSobolev.lean, L311–708, file now 712 lines; `exists_covariantGNSConstant`): PASS WITH NOTES (Opus, static).
- The statement is SAME as the plan and matches TeX L3420–3426: ‖φ‖_∞ ≲ ‖φ‖_r + ‖φ‖_r^{1−θ}‖∇_Bφ‖_r^θ for θ ∈ (0,1), r ≥ 1, θ ≥ 2/r, uniformly in B. It is true at the endpoint θ = 2/r, where r > 2 and ∫ s^{−1/2−1/r} converges. K is uniform, and the statement is non-vacuous.
- The proof follows the planned route. It interpolates Hölder rows, integrates by parts once periodically, and integrates the time derivative from 0. It splits the heat flow using the landed kernel bounds, with the exponent arithmetic checked. It chooses the time t = (U/G)², treats U = 0 separately, and takes the covariant step through the regularized norm with ε → 0. Integrability is shown before every split, and the proof uses no tsum.
- N1 is byte-identical. Only imports, the module title and the file closer changed.
- Notes:
  - `_hθ` and `_hr` are used despite their names.
  - The statement assumes C¹ data, a scope restriction that the TeX does not state.
  - Compilation is unverified by the auditor; it is covered at the gate.

J195 (#97 H2, E1, E3, E2; Prelim/GeometricIdentities.lean → 671 lines, Prelim/DiamagneticComparison.lean → 943 lines): all four PASS WITH NOTES (Opus, static).
- Existing declarations are unchanged: only an inserted section, plus imports that each supply a used lemma. Statements are identical to the plan. TeX citations were checked against the pinned source (sha256 matches).
- H2 `integral_inner_covariantCurl_eq_codiff` (L2842–2847): ⟨curl_A C, F⟩ = ⟨C, d_A^*F⟩ for any skew action. Integrability is shown before both splits, and the IBP is applied twice.
- E1 `exists_classical_flatHeat_endpoint` (L3430–3439): Duhamel with zero forcing, then the landed endpoint Strichartz bound. The ⨆ is a genuine bounded supremum. Narrower than the TeX: requires C^∞ data up to t = 0.
- E3 `flatHeat_energy_decrease_eq_gradient` (L3465–3467): holds at the closed endpoint. Proved through the landed covariant heat identity with unit weight and zero action/forcing.
- E2 `exists_flatHeat_subsolution_endpoint_of_decrease` (L3470–3483):
  - The weak inequality is a genuine distributional subsolution, not a bridge: the integrand is continuous on the compact slab, so Fubini applies.
  - The comparison f ≤ e^{tΔ}f(0) is proved via backward-heat test functions, smooth time cutoffs and the limit p ↓ t. The energy drop D ≥ 0 is proved, so √D takes no junk value.
- Hygiene is clean and imports are acyclic.
- Notes: underscore names on used hypotheses; a redundant HasCompactSupport hypothesis; D ≥ 0 could be exported separately.
