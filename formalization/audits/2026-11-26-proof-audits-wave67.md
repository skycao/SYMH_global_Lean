# Proof audits, wave 67: #98 lollipop difference and the first decay components

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited.

## J248 — lollipop difference (`Stochastic/LollipopDifference.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement:** byte-identical to the brief; the helpers are private.
- **Fidelity: OK.** It matches `le:lollipop_difference` (L13102ff.):
  - the window (0, T/2] with terminal T, and the connection noise only;
  - the bound `D·M_T(B_s,1)²(M_T(B,1)+M_T(B_s,1))·T^{(1−κ)/2}K`, with D chosen before the data;
  - the rotated kernel `Ad_{g(T,x)⁻¹} q_B Ad_{g(s,y)} − q_s`;
  - the L² norm over `volume.prod P` = E‖·‖²_{L²}.
- **Stochastic construction: OK.**
  - Z is the a.s. lower-cutoff limit of the frozen pathwise integral (A-013), identified with the
    cylindrical vector integral, so it is not a `limUnder` default.
  - The slice second moment is an Itô isometry.
  - The hypotheses are those under which the sealed `admissible_timescale_general` produces the
    witness.
- **Notes:**
  - N1: the use at L14805 also needs conditioning on 𝓕_{t_m} with a restarted window and random
    background and gauge, and the law of Ad_g̃ ξ given 𝓕_{t_m}. That job supplies both.
  - N2: a private local topology instance follows an existing pattern.
- **Integrity: OK.**

## J251 — same-noise midpoint composition (`Stochastic/NearYMWholeSlabComposition.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement:** byte-identical to the brief (decay plan, job 4); two private helpers.
- **Fidelity: OK.**
  - A single strongly measurable, L², spatially continuous Z is the a.s. lower-cutoff limit of the
    direct kernel-to-t integral over (0, b].
  - On one a.s. event, Z equals the propagation from b to t of every midpoint distribution
    identified with the tested convolution (L12983, L14787–14798).
  - The identification `NearYMWholeSlabTestedMidpoint` pins each tested component by uniqueness in
    L², and the consumer can supply it.
- **Soundness: OK.** The internal initial-class exponent and mollifier only build a canonical
  operator and do not leak into the statement.
- **Note:** the full-slab assembly (job 6) instantiates b = T/2 and rewrites T − T/2 = T/2.
- **Integrity: OK.**

## J250 — curvature-derivative jets (`Stochastic/NearYMWholeSlabCurvatureJets.lean`)

Verdict: **PASS WITH NOTES**.

- **Statement:** byte-identical to the brief (decay plan, job 1); nine private helpers.
- **Fidelity: OK.**
  - `covDivCurvature` is the codifferential, whose squared norm equals ‖∇F₀₁‖² by
    `norm_covDivCurvature_sq` (R-051(4)).
  - The bounds D(r) ≤ K e^{KM(r−a)} D(a) and ‖∇^w F(r)‖_∞ ≤ K e^{KM(r−a)} d^{−|w|/2} D(a) are
    the smoothing estimate of L12854–12873. The Lean form drops the source's (log|log T|)^{12}
    factor, so it is at least as strong where used.
  - Only the curvature bound at a is assumed; its spread to [a, T] is proved.
- **Non-vacuity: OK.** K depends only on A and S, and the growth factor on job 2's window can be
  pushed below any power by the choice of a₀.
- **Note:** for a non-integrable B, `nearYMWholeSlab_dissipation` could take the junk value 0;
  every planned use assumes `IsYMFlowOn` on the closed slab, which excludes this.
- **Integrity: OK.**

## Lead's checks

The full gate on the combined state (`scripts/check_all.sh`, CHECK-ALL OK).
