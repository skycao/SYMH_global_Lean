# Proof audits, wave 36 (#103 §5.3 and #106): first §5.3 proof steps, the quadratic identity

Each job had one independent Claude Opus 5.5 audit, read-only. No auditor wrote what it audited.
The lead also checked each job: a targeted build, the statement against the brief, `#print
axioms`, and a plain `lake env lean` of a copy of each file.

## J148: §5.3 Jobs 1a and 1b (PASS WITH NOTES)

The job adds two files:
- `Deterministic/IterationParameters.lean` (130 lines);
- `Deterministic/IterationBackground.lean` (627 lines).

**Results.**
- `Proofs.IterationParameterBounds` collects the scalar inequalities among γ₀, γ₁, a and ϰ.
- `Proofs.eventually_iterationParameterBounds_internal` shows they hold eventually as γ₀ ↓ 2,
  γ₁ ↓ 4, a ↓ 0 and ϰ ↓ 0, nested in that order.
- `Proofs.exists_iteration_cutoff_internal` is a scalar cutoff lemma.
- `Proofs.exists_iterationBackgroundBounds_of_admissible_witness_internal` gives the background
  bounds `IterationBackgroundBounds` for every witness that satisfies the sealed
  `RoughAdmissibleWitness ∧ RoughSameGaugeHeatBounds` (A-033). These bounds are:
  - the trace `∃ B₀, IsDeterministicBackground S κ T B₀ B`;
  - the zeroth and second curvature norms and the Gronwall factor (e:Fpert_B_bounds);
  - the curvature supremum (e:F_bounds);
  - the rough jets of U and L.

**Checks.**
- The statements equal the planned text.
- The binder nesting agrees with L2524, and all 30 scalar fields are proved in that regime, so
  the structure is not vacuous.
- The constant KB depends only on S, C₀ and Krough.
- The trace is genuinely proved from the witness.
- No junk-value tricks; standard axioms only.

**Notes.**
1. One proof step relied on a lakefile option, so a plain `lake env lean` failed. The lead
   applied a one-token fix (`norm_nonneg S.bracket.toContinuousBilinearMap`). The file now passes
   a plain `lake env lean`.
2. `second` is stated with t^{−a/10} on the prefix. The TeX has T^{−a/10}. The t form suffices
   for every use checked.

## J149: §5.3 Job 4, the mid4 current absorption (PASS WITH NOTES)

The job adds `Deterministic/IterationCurrentAbsorption.lean` (159 lines).

**Result.** `Proofs.exists_iterationCurrentAbsorption_of_prefixBounds_internal`. The conclusion
matches mid4 (L7537–7542):
- the replaced current norms are finite;
- their weighted sum of squares is at most `ε·Δ₄ + K t^{−1+κ}`.

**Checks.** The three estimate premises are internal-helper inputs, and each is supplied in the
intended use:
- the two non-divided S3 products;
- the Job 2 current replacement, which is the unsquared form of L6809–6810.

K is uniform. No junk-value tricks; standard axioms only.

**Notes for the assembly.**
- S3 is stated for the large-Higgs component h, so the assembler must pass that component.
- The replacement constant must be uniform. Job 2 provides this.

## J150 (#106): the quadratic identity for the concrete inputs (PASS WITH NOTES)

The job adds `LocalTheory/CutoffAnsatzQuadratic.lean` (314 lines).

**Result.** `Proofs.cutoffEnhancedAnsatz_quadratic_identity` is the quadratic premise of step 3a
(`Proofs.cutoffMildIdentity_of_localMap_fixedPoint`) for the frozen inputs
`cutoffEnhancedAnsatz S B T χ ρ q p w m`, for every noise path. It has two data premises:
- continuity of B on `[ε², T]`;
- joint continuity of the cutoff linear field and its first spatial partials on `[ε², T]`.

The second is what #106 still has to prove almost surely.

**Checks.**
- Integrability of every Duhamel integrand is genuinely proved on the compact active domain, so
  neither side of the identity is a Bochner default value.
- ε = (2^m)⁻¹ agrees with the frozen definitions.
- Four premises are unused, which is harmless.
- Standard axioms only.

**Note.** The auditor's checkout had stale build outputs, so it could not apply step 3a with this
theorem in its premise slot. The lead ran that check on the landing state, and it typechecks.

## J151: §5.3 Job 2, the deterministic solution and its localized estimates (PASS WITH NOTES)

The job adds `Deterministic/IterationSystemBounds.lean` (799 lines).

**Result.** `Proofs.exists_iterationSystemBounds_of_background_internal`. It constructs:
- the deterministic pair (C, H);
- the large Higgs component h;
- the two linear Higgs propagations;

all on every prefix, with the localized estimates later steps use. K and T₁ are chosen before T,
the fields and the data. No premise beyond the brief's.

**Checks.**
- **Clauses.** Every clause matches L7240–7300 and the §5 results it rests on:
  - the system and the fields on B;
  - the bound on the rough linear part;
  - the remainder supremum;
  - the connection energy;
  - the C-jets, where the second TeX term is absorbed for t ≤ 1;
  - the Higgs remainder;
  - the current replacement, the square root of the term used at L7529–7533;
  - the L⁴ comparison, which is exactly L7581.
- **Quantifiers.** K depends only on KB and the §5 constants. The ϰ cutoff intersects with the
  L2524 order.
- **Construction and identifications.** (C, H, Rlin, h) come from the sealed A-032 anchor, and
  Plin from the regular linear construction. Each prefix is identified by the sealed A-026 and
  S2 uniqueness, the rough heat uniqueness, and a new Lʳ-contraction argument. All are sound.
- No junk-value tricks; standard axioms only.

**Notes.**
1. The smallness clause bounds the frozen `deterministicSmallness` at horizon t. That uses
   M_t(B, 10). The TeX's eq:Sdet-size-estimate (L7253–7255) uses M_t(B, 100) and the horizon-T
   norm. The Lean form is what the §5 anchors consume, and no consumer in L7237–7330 needs the
   literal form.
2. A private lemma duplicates one in `IterationBackground.lean`, and there are a few double
   blank lines. Both are cosmetic.
