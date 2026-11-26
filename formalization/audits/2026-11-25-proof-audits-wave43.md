# Proof audits, wave 43 (#106): Job 10a

One independent Claude Opus 5.5 audit, read-only. The auditor did not write what it audited. The
lead also checked the job: targeted build, statement against the plan, `#print axioms`, plain
`lake env lean`. At landing the lead added the missing "Internal (#106)" docstring on the main
theorem.

## J166

J166 (#106 Job 10a; Stochastic/CutoffParaCovariantRows.lean 1499, CutoffParaMeanDefect.lean
1373, …Two 1460, …Three 1462, …Four 1490, …Rate 408 lines): PASS WITH NOTES (Opus).
- `cutoffParaMeanDefect_rate` equals plan §10a with F1 (q = 8/κ, rate exponent κ/8). It gives
  what Jobs 10b and 13 consume: measurable defects, a measurable limit, the uniform bound
  C·T^{−3δ} in L^{8/κ}_t L^∞_x, and the rate.
- The Wiener-mean identification is correct.
  - The frozen resonant tsum equals a finite sum (checked definitionally).
  - The subtraction (σ+cRho)/4 matches the frozen `makeEnhancedData`.
  - Joint integrability is proved before Fubini, so the mean is a genuine value.
- Hypotheses: only hχ. Helper conditions are discharged and every Remaining* proposition is
  proved. The loss T^{−3δ} = Λ³ comes from `Admissible`.
- The proof is genuine:
  - the bare triangle envelope;
  - the band estimate, with gain max(K,N,L)^{−1+4κ};
  - a cutoff-difference factor summable over dyadic triples;
  - a measurable geometric Cauchy limit;
  - the flat part, via the SEALED explicit integrals, with the log correction in L^q.
- Notes:
  - the limit is stated per ρ; the source's ρ-independence (L11695–11697) is not stated, and
    Jobs 10b and 13 do not need it;
  - CutoffParaCovariantRows.lean has 1499 lines;
  - six files instead of the plan's two.
- Hygiene clean; no Main modules; axioms standard.

## Job 11 (not in this wave)

J172 (#106 Job 11, `cutoffDerivativeWick_control`) also passed its audit (PASS WITH NOTES). It
imports a Job 9 module still in progress, so it lands with Job 9, and its audit is recorded
then.
