# Proof audits, wave 53: #100 H7 assembly, H4 closure, H8

One independent Claude Opus 5.5 audit per worker job, read-only. No auditor wrote what it
audited. The lead checked each statement textually against its reviewed or repaired target.

## J214 — H7 assembly (measurable deterministic preparation)

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/MeasurableOrdinaryPreparation.lean` (876 lines). `IsLAdmissible` and the target match the reviewed plan text (lead's check).
- Statement sanity:
  - `IsLAdmissible` is satisfiable. ε is a positive minimum of the component thresholds, fixed after `C₀, γ₀, a, ϰ`.
  - `δ₀ = 1` is legitimate, because the proof uses only `0 < δ`.
  - The cap is measurable and lies in (0, 1].
  - `d` is a plain structure literal with no junk branch.
  - All 16 `IsPrepared` conjuncts come from the H7 pieces: terminal witness, gauged Higgs, initial class, deterministic pair, kernels.
  - `EqOn` and the `IsInitialClassFlow` continuation to 2·cap come from the measurable extension.
  - The loss bound is proved for the same background as the one fed to the pair, the kernels and the extension.
  - Every measurability clause is present.
- The gauge comes consistently from the terminal rough background theorem.
- Forbidden constructs: none. Module form OK. `@[expose]` OK. The import closure (533 modules) avoids the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - N1: the terminal normalization `g(cap) = 1` is proved by the ingredient but not exported; `IsPrepared` does not carry it. Add it later only if the restart gluing needs it.
  - N2: it must land together with the H7 piece files.
  - N3: some hypotheses are unused (harmless).

## J211 — H4 closure (repaired)

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryCertificateClosure.lean` (611 lines).
- Statement: the reviewed H4 target `certifiedAt_mono_and_closed_internal` with exactly the three lead-approved repairs (checked clause by clause):
  - R1: `IsInitialClassFlow S (kappaOf ϰ) (2 * cap) d.A₀ Bext`.
  - R2: `(cap : ℝ) ≤ 1 / 128`.
  - R3: `sizeAt … < ⊤` inside the Cauchy disjunct.
- Counterexample to the original (R1): convincing.
  - The running tests at T = cap read `Bext` on all of (0, 2·cap], but `EqOn` pins it only on (0, cap].
  - Changing `Bext` only at time 2·cap either removes the propagation (norm ⊤) or makes the terminal Higgs covariant term arbitrarily large, through the action of `Bext (2·cap)` on V.
  - Shorter certificates are unchanged (take a small nonzero path), so τ = cap is not attained.
- R1 is the minimal natural repair, and the H7 preparation provides exactly this hypothesis.
- R2 is harmless: the chain has cap ≤ T₀ ≤ 1/128.
- R3 is vacuous on the explicit-local-event branch. On the Cauchy-only branch it cannot be avoided, since Cauchy distances do not bound sizes.
- `linearTests_tendsto_left_internal`: data hypotheses only. It gives exactly the left limit that the J207 endpoint lemma consumes.
- Forbidden constructs: none. Module form OK. Imports avoid the DRAFT_SORRY anchors. HARD RULE 2 OK. Naming OK.
- Notes:
  - Record the R1 counterexample in FINDINGS.
  - A consumer of the Cauchy-only branch must supply finite `sizeAt` at the cap.

## J212 — H8 closed local solution for an accepted path

Verdict: **PASS WITH NOTES** (independent Claude Opus 5.5 audit, read-only).

- File: `Global/OrdinaryClosedStep.lean` (499 lines). The vocabulary `StepPath`, `IsClosedStep`, `PathwiseLinearFacts` and the target match the reviewed plan text (lead's check).
- Statement sanity:
  - The SYMH limit is derived through `isSYMHLimitOn_of_canonicalFamily`.
  - The state decomposition equalities hold on `(0, τ]`.
  - The traces and continuity are proved.
  - `PathwiseLinearFacts` is a genuine pathwise property of `w`; the Dirac/⊥ inputs are inert.
- HARD RULE 2: hypotheses are data plus the plan's explicit inputs (`PathwiseLinearFacts`, `certifiedAt`, `InitialClass`, loss and Higgs-split bounds). All seven helpers are private and proved.
- Sealed results only: the sealed `localPropMain` (A-034) is applied in its frozen binder order. The import closure (703 modules) contains no `Proofs/Main` module.
- Forbidden constructs: none. Module form OK. `@[expose]` OK. Naming OK.
- Notes:
  - `IsClosedStep` puts no size condition on the rough part `u.state t` (`Aminus`, `Hminus`); later items must control it via `u.A` and the smooth part.
  - The linear limit in the conclusion is the certificate's fixed-reference pair.
  - The horizon `T₀` shrinks to the minimum of the local and deterministic horizons.

