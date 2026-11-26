# Proof audits, wave 42 (#106): Job 6

One independent Claude Opus 5.5 audit, read-only; the auditor did not write what it audited. The
lead also checked the job (targeted build, statement against the plan, `#print axioms`, plain
`lake env lean`). At landing the lead added the two missing "Internal (#106)" docstrings.

## J171

J171 (Stochastic/CutoffVarianceCovariantRows.lean 977, CutoffVarianceDefect.lean 828, CutoffVarianceDefectTwo.lean 810 lines; #106 Job 6): PASS WITH NOTES (Opus).
- cutoffVarianceDefect_control equals plan §6 (q = 8/κ, bound C·T^{−2δ}, rate C·T⁻¹, exponent κ/16); MixedNormControl's three parts are what Jobs 7 and 8 consume; varianceDefect = E[L⊗L] − σ·cov proved with actual integrability, matching the frozen powerTwo subtraction and TeX L11468–11474.
- Hypotheses: only χ ∈ dyadicCutoffClass; loss bounds derived from Admissible's lossFactor ≤ T^{−δ}.
- Proof genuine: Wiener isometry on closed rows; finite dyadic partition collapsing to the regulated kernel; remainder via early/late kernel covariance bounds and a lag envelope; the rate from the regulator plateau (γ = κ/32); the flat scalar log majorant into L^q_t.
- Notes: the main theorem is in CutoffVarianceDefectTwo.lean (Jobs 7 and 8 import it); rate route differs from the plan (regulator plateau only), sound; missing "Internal" docstrings on the two main theorems (added at landing).
- Hygiene clean; F4 exports present; axioms standard.
