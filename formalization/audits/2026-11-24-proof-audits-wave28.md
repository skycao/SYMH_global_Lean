# Proof audits: wave 28 internal steps for #103 (§5)

Seven worker jobs, each audited once by an independent Claude Opus 5.5 agent that did not write it
(read-only). Every verdict is PASS or PASS WITH NOTES, and no proof needed a fix. Scan S25-E drafted
the statements, and its independent statement review passed them with no fixes and added G1 and G2.
Each audit also compared the delivered statement with its draft. The orchestrator then rebuilt all
eight modules on `main`, compared the statement texts with the drafts, and ran `#print axioms`
(`propext`, `Classical.choice`, `Quot.sound` only for all eleven theorems).

| Job | Declarations | File | Verdict |
|---|---|---|---|
| W28-J1 | `isCovHeatPropagation_mono_horizon`, `covHolderNorm_mono_horizon` (G2); `eventually_exists_deterministicSystem_bootstrap_prefix` | `Deterministic/SystemRestriction.lean` (appended), `Deterministic/SystemBootstrap.lean` | PASS WITH NOTES |
| W28-J2 | `exists_flatZeroTrace_value_firstJet_le` | `Deterministic/SystemFlatTrace.lean` | PASS WITH NOTES |
| W28-J3 | `exists_regularLinearHiggs_with_covHeatPropagation` | `Deterministic/RegularLinearHiggs.lean` | PASS |
| W28-J4 | `exists_torusC1Path_of_contDiffOn`, `deterministicSystem_eqOn_of_eq_left` (G1); `exists_deterministicSystemSol_restart_window` | `Deterministic/SystemPositiveSlab.lean` | PASS WITH NOTES |
| W28-J5 | `exists_higgsRemainderNorm_decay_of_finite_jets` | `Deterministic/HiggsRemainderEstimates.lean` (appended) | PASS WITH NOTES |
| W28-J6 | `exists_deterministicSystem_difference_firstJet_prefix_le` | `Deterministic/SystemUniqueness.lean` | PASS WITH NOTES |
| W28-J7 | `exists_deterministicSystemSol_of_prefix_jet_bound` | `Deterministic/SystemExistence.lean` | PASS WITH NOTES |

## W28-J1: horizon restriction and the prefix bootstrap (L6923–6965)

Statements identical to the drafts; the only change is an `omit [FiniteDimensional ℝ 𝔤] in` for
an unused section instance. Every `toReal` follows a finiteness proof: `R < ⊤` from the smallness
hypothesis, finite losses from `deterministicBackground_losses_lt_top`, and `M t, P t < ⊤` on the
prefix. All time exponents are positive. The continuity argument perturbs the thresholds by ε > 0,
which covers zero data. The constants `c₁, K` depend only on `(S, C₀, κ, r, E)`. The conclusions
are the displays L6733–6734 on every prefix. Notes: `ht : 0 < t` is unused in the two G2 lemmas
(harmless); the `∀ t ∈ Ioc 0 U` clause is redundant but proved.

## W28-J2: flat first-jet estimate from a weak zero trace (L6921, L7054–7057)

Statement identical to the draft. The Duhamel identity is genuine. Integrability of the
`C(Torus2, E)`-valued integrand comes from `exists_norm_volterraIntegral_le`, so the integral is no
junk value. The zero-lag kernel occurs only at `s = t`, which `Ioo` excludes. All `rpow` bases are
positive. The weak trace is used against the heat row with an `O(r^{1−a})` lag error, on a
nontrivial filter. The constant depends only on `β`. The hypotheses `0 ≤ a, 0 ≤ β, 0 ≤ M` are
unused but harmless. Note: consumers on shorter prefixes need restriction of `HasWeakInitialTrace`
and `IsClassicalSolOn`, which W28-J6 proves privately.

## W28-J3: regular linear Higgs with strong Lʳ trace (L6815–6816, L6894)

Statement identical to the draft; PASS. The strong Lʳ trace is a genuine limit of an
`ℝ≥0∞`-valued `eLpNorm` along `𝓝[Ioc 0 T] 0`. `Lreg` is the existence witness of the landed
`exists_isCovHeatPropagation_with_estimate_of_roughEvolution`. The divergence-bound input is
derived from `IsDeterministicBackground`, not assumed. Negative Hölder membership of the regular
datum is proved from the Lʳ-to-L^∞ smoothing bound and density. Note: that conjunct is redundant
(review item 2).

## W28-J4: C¹ paths, positive-slab uniqueness and the uniform restart (L6921)

Statements identical to the drafts. The restart window `ε = δ/2` is fixed before the start time and
the data ball, so it is uniform. The window is never degenerate. The restarted fields are the value
components of the C¹ paths, solving the true expanded system (`systemSlabForce_eq`). Uniqueness
propagates from the left slice by a closed-set continuation with a uniform short Duhamel
contraction. Every hypothesis is used. Note: the local instance alias `slabJetNormedSpace` was
exported publicly; the orchestrator made it `private` before landing (no other change).

## W28-J5: remainder first-jet decay from finite jets (L7054–7063, L7106)

Pure append, plus three proof-only imports. Statement identical to the draft. Finite norms turn into
pointwise bounds through `ofReal_le_iff_le_toReal`. The flat lemma is applied with `a = κ/2`,
`β = 1/2 + κ`. The unweighted `j = 0` term of `higgsRemainderNorm` is bounded honestly. Note: `D`
depends on the data. This is allowed by the statement and suffices for the consumer, which needs
only qualitative decay.

## W28-J6: short-prefix difference bound (uniqueness companion)

Statement identical to the draft. Finiteness is shown before every `toReal`, and the conclusion
never comes from `⊤ ≤ x·⊤`. Essential and true suprema are identified by continuity. Both flat
difference forces are bounded by `(P · 2δ(t)) s^{−(1/2+κ)}`. The connection difference's weak zero
trace comes from the two uniform traces, the Higgs difference's from the common `H₀`. `D` is fixed
before `t`, so it is uniform in the prefix. Notes: the companion will need public internal forms of
two private helpers (finiteness of the difference norm; essential supremum equals the pointwise
supremum).

## W28-J7: continuation under a common prefix bound (L6921)

Statement identical to the draft. The restart window is fixed before the supremum. The chain
`a < U < T`, `b = min T (a+ε)` forces `b = T` at the endpoint. Gluing agrees on `[a, U]` by G1 and
keeps both initial traces and `C 0 = 0`. The glued norms are finite, bounded by four times the
maximum of the prefix and compact-slab bounds. `hbound` is used only as review item 9 says, at
each prefix and at `T`, and is not a disguised conclusion. Note: the existence provider still needs
`hstart` (the short-time construction, in progress).
