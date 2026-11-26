# Proof audits, wave 78: #98 J, I, K, L and M

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited. With this wave every row of the #98 statement sheet is proved unconditionally.

## J276 — second fluctuations (`Global/ModifiedSecondFluctuations{,Two}.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement: OK.** `secondFluctuationGoal_internal_thm` adds no hypothesis. Both `…_of_…` helpers are
  discharged from the proved E, J12 and F theorems.
- **Fidelity: OK** (L15239–15300).
  - Centering is at `G j` (TeX `F_{t_m}`), and the excess at `G (j−1)`.
  - Each of the three terms (bracket, Gaussian linear, curl square) reaches `T^{−1+2κ}`.
  - On the integer-cap set the excess uses the square root of E's crude moment times F's integer-cap
    moment; off it, the bound `(x−a)_+^p ≤ a^{p−q}|x|^q` and a tower.
  - q satisfies p(1−κ) ≤ qκ. The constants follow the order of `ForModifiedRuns`.
- **Notes:**
  - the jump-case modules are used in place of the frozen Section 10 lemmas, with their hypotheses
    discharged;
  - I's unsigned bounds are reproved locally;
  - one docstring range is loose.

## J272 — near-YM expectation (`Global/ModifiedNearYMExpectation{,Two,Three,Four}.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement: OK.** `nearYMExpectationGoal_internal_thm` adds no hypothesis. Every helper on the
  path is discharged, and E's theorem is used directly.
- **Outgoing-bounds variant:** line-identical to the C7 proof except that the outgoing-cap step is
  replaced by the growth inequality. That step served only to obtain the loss factor, and the
  inequality is discharged from the incoming preparation.
- **Explicit threshold:** it differs from C7's proof only in four renamed private helpers. The filter
  `≥ 108‖bracket‖` becomes a hypothesis, which is applied after the top-level `C₀` filter, so the
  order of `ForModifiedRuns` holds.
- **Curl-square mean:** the deterministic trace is identified with the stochastic mean through the
  uncentered Wiener isometry on the same noise.
- **Signed comparison and conditioning: OK.** This covers:
  - the predictable source rotation and the terminal gauge pairing;
  - C's rotated difference;
  - the conditioning at `R.G m` through E's partial-history law;
  - the C3 completion mask.
- **Constants:** b and η are chosen before δ₀.
- **Integrity: OK.** No `set_option`, and no tracked file (including C7) was changed.
- **Notes:**
  - `nearYM_dissipation_cont_internal` is public without a docstring (follow-up);
  - J7 is not used, because the outgoing bounds come from `OrdinaryMapData`;
  - the cross term is shown to have zero mean, which is stronger than the source;
  - about 600 lines of C7 private helpers are duplicated.

## J277 — main iteration (`Global/ModifiedMainIteration.lean`)

Verdict: **PASS WITH NOTES** (audited in its conditional form; the lead checked the unconditional
discharge).

- **The `K = 0` witness** `Y = ΔX + 3·Cchange/T` moves all content to
  `condMoment (R.G m) p (X(j+1) − X j + Cchange/T)`.
  - `condMoment` clips at 0, so this is the source's positive-part moment (L14315–14331).
  - It is proved in `main_excess_moment` from F, G, H, I and J.
  - `MainAt` is not weaker than the source and matches what #87 needs.
- **Fidelity: OK.**
  - The four drift branches match L14923–14935.
  - The nine error terms use up exactly the drift `−3C/T`.
  - The initial step uses J8, J5b's crude bound and the lifetime tail, with R-058's `2^(4p)`.
- **Notes:** `Y 0` uses natural-number subtraction (harmless); one docstring range is loose.

## J278 — uniform moments (`Global/ModifiedUniformMoments.lean`)

Verdict: **PASS WITH NOTES** (audited in its conditional form; the lead checked the unconditional
discharge).

- **Fidelity: OK.**
  - The sheet's #87 recipe is followed exactly, and only the components of `MainAt` are used.
  - K's witness gives exactly #87's premise `(Y − ⅔D)_+^p`.
  - The clock divergence comes from countable horizons, and the literal supremum and limsup over m
    from #87.
- **Real-horizon versions:** they are built through the J0a measurable selector on the same base,
  since `D.next` is not known to be measurable. Its endpoints agree with the run almost surely, and
  `indep_testedWienerPath_shiftNoise` at the zero stopping time gives the constant versions. This is
  sound and needed (route note).
- **Integrity: OK.**

## J279 — full packet (`Global/ModifiedPacket.lean`; `Global/ModifiedStepPacket.lean` refactor)

Verdict: **PASS WITH NOTES** (audited in its conditional form; the lead checked the unconditional
discharge).

- **J13 refactor:** `modifiedStepEstimatesGoal_internal_thm` keeps exactly its statement.
  - `stepEstimates_forModifiedRuns_internal` is universal, in the form of `ForModifiedRuns`.
  - `withModifiedRun_of_forModifiedRuns_internal` follows the order of `WithModifiedRun`: the
    filters, then J0d's `Krough`, `c₄`/`cᵣ` as minima, `Kmid`, the minimum ε₀, `Cchange` before δ₀,
    and the bounds per mollifier. The run is built once.
- **Packet:** all nine row families are evaluated on one J0d run. The conjuncts match
  `modifiedPacketGoal` definitionally, and the constants independent of δ are chosen before δ.
- **Notes:** the docstring of `_of_rows` does not say it is conditional; H and J must land first or
  together (they do).

## Lead's checks

- **Unconditional discharges.** `mainIterationGoal_internal_thm`, `uniformIterationGoal_internal_thm`
  and `modifiedPacketGoal_internal_thm` are one-line applications of the audited conditional
  assemblies to the proved I, J, K and L theorems. The builds succeeded in import order, so the
  graph is acyclic, and `#print axioms` shows standard axioms only.
- **#651 (collaborator PR):** it extends `InvNorm/GaugeInvNormSlabHiggs.lean` within the scope
  approved on #104. The only removed lines are one import and two `open` lines, which were
  reorganized. Every pre-existing declaration keeps its statement.
- **Gate:** `scripts/check_all.sh` on the combined state (`main` `5485814` + #651 + this wave): CHECK-ALL OK.
  This audit record was added after the gate (documentation only).
- `#print axioms` of `modifiedPacketGoal_internal_thm`, `uniformIterationGoal_internal_thm`,
  `mainIterationGoal_internal_thm`, `nearYMExpectationGoal_internal_thm` and
  `modifiedStepEstimatesGoal_internal_thm`: `[propext, Classical.choice, Quot.sound]` for each.
