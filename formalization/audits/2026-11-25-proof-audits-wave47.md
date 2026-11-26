# Proof audits, wave 47 (#106, #105): Job 13, the Job 16 event, the conditional provider

Three independent Claude Opus 5.5 audits, read-only. No auditor wrote what it audited. The lead
also checked each job (targeted build, statement against the plan or the frozen anchor,
`#print axioms`, plain `lake env lean`). The lead checked the four one-line fixed theorems
(`cutoffDerivativeEntries_control`, `cutoffEnhancedData_size_tail_and_cauchy`,
`exists_cutoffEnhancedData_event`, `covariant_local_wellposedness_internal`) textually against
plan §14–§16 and the frozen anchor L51–70: all SAME. At landing the lead added the missing
"Internal (#106)" docstring to Job 13's main theorem, and made the provider helper's docstring
name its hypothesis.

## J174 (Job 13)

J174 (#106 Job 13; Stochastic/CutoffDerivativeLastContraction{Rows,,Two,Three,Four}.lean, 1159/1197/1040/1469/820 lines as audited; Four is 823 after the landing docstring): PASS WITH NOTES (Opus, static).
- `cutoffDerivativeContraction23_control` equals plan §13 with F3. It is exactly the `h23` hypothesis of the Job 14 conditional.
- It is about the actual renorm23:
  - the diagonal identity is proved with integrability, discharged a.e.;
  - the principal term comes from Jobs 10a and 5 at q = 8/κ (F1);
  - the outside covariance is identified exactly;
  - the band expansion and exchange use product integrability and `integral_integral_swap`, with no junk values;
  - countable a.s. events.
- The analytic steps are genuine:
  - the low band, via the frozen localized paracontrolled structure;
  - the inside kernel: support, L², gain, lag window, time integration;
  - the three-leg Gaussian envelope;
  - the Job 5 multiplier at 8/κ;
  - geometric band moments and plateau, keeping p^{1/2};
  - the time loss 4δ ≤ 3λ₁/2, which matches lossfactor⁴.
- `_hTrace` is unused, consistently with TeX L12213–12222, which assumes only equivariance.
- Hypotheses are data only. Conditional helpers are discharged and the UniformBound instances are non-vacuous. Hygiene is clean.
- Notes:
  - the main theorem had no docstring (added at landing);
  - an unused public conditional helper, `renorm23_control_of_commutator`;
  - 5 files instead of 2.

## J180 (Job 16, conditional)

J180 (#106 Job 16; Stochastic/CutoffEnhancedDataEvent.lean, 162 lines; internal conditional `exists_cutoffEnhancedData_event_of_tail`): PASS WITH NOTES (Opus, static).
- `hTail` is token for token the Job 15 conclusion, and the conclusion is token for token plan §16. Nothing is strengthened.
- The construction is genuine:
  - U < ⊤ a.s. from the Gaussian tail;
  - LinearFacts and SoftLimit come from the landed a.e. lemmas;
  - E₀ is the complement of a measurable null superset, so P E₀ = 1;
  - E = E₀ ∩ {Urep ≤ T^{−λ₁}} uses the measurable representative;
  - the complement bound holds a.e.;
  - at R = T^{−λ₁/2}, R² = T^{−λ₁}, and c = min(d, λ₁) is chosen before Ω.
- It gives exactly the premises of the SEALED localPropMain: D is definitionally I.D, the size holds on E, and the distance and facts hold on E₀ ⊇ E.
- Note: the Assembly105 plan's `CutoffEnhancementGoodEventStatement` (∀ χ inside the filters, IsYMFlowFrom) does not follow literally. The provider must fix χ first and use IsInitialClassFlow, as the J181 brief already directs.
- HARD RULE 2: one allowed conditional on a distinctly named internal helper. Hygiene clean; the closure is entirely on main.

## J181 (#105 provider, conditional)

J181 (#105 provider, internal conditional; LocalTheory/LocalAssemblyProvider.lean, 307 lines; `Proofs.covariant_local_wellposedness_of_enhancementEvent`): PASS WITH NOTES (Opus; two scratch Lean runs).
- The conclusion equals the frozen anchor L52–70 except for the ruled `Type u` binder. A scratch copy of the frozen statement, verbatim with `Type*`, was proved by the one-line application. The universe unifies, so the seal is not blocked.
- `hEvent` is textually the Job 16 conclusion, quantified over χ. χ is fixed (`dyadicCutoffClass_nonempty`) before any filter.
- Every frozen premise is used as given, with nothing strengthened or weakened.
- The construction:
  - I is built from the frozen q and p and the internal p′ for oneFormAct;
  - I.Admissible is proved field by field;
  - the event is intersected with the a.e. linear facts with equal measure;
  - the SEALED localPropMain is applied with its actual premises;
  - each cutoff solution is recovered;
  - closed convergence follows via isSYMHLimitOn_of_canonicalFamily;
  - c₀ and c are fixed before Ω and ρ (R-043(2)).
- HARD RULE 2: hEvent is the only extra hypothesis. HARD RULE 4: the closure has no Frozen.Main anchor other than IsSYMHLimitOn, no Proofs.Main and no root. Axioms are standard and hygiene is clean.
