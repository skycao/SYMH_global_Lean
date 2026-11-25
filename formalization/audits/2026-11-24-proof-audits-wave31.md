# Proof audits: wave 31, §5 remainder closing and large-Higgs uniqueness (#103)

Two worker jobs, each audited once by an independent Claude Opus 5.5 agent that did not write it (read-only). Both are PASS WITH NOTES, and neither needed a proof fix.

| Job | Declaration | File | Verdict |
|---|---|---|---|
| J21 | `exists_higgsRemainderNorm_le_of_system_bounds` (L7059–7113; reviewed in scan S25-E, item 7) | `Deterministic/HiggsRemainderClosing.lean` | PASS WITH NOTES |
| J22 | `largeHiggs_eqOn` (G1; reviewed in scan S30-H) | `Deterministic/LargeHiggsUniqueness.lean` | PASS WITH NOTES |

---

# Proof audit J21 (#103): `Proofs.exists_higgsRemainderNorm_le_of_system_bounds`

Auditor: independent Claude (Opus 5.5) proof auditor, not the author. Nothing in the repository was edited.

**Object:** `jobs/snap-W31/HiggsRemainderClosing.lean`, 938 lines. It is byte-identical to the live
`mathlib_project/YangMillsGlobal/Deterministic/HiggsRemainderClosing.lean` (checked with `diff`).

**Verdict: PASS WITH NOTES.** None of the notes blocks landing.

## 1. Statement fidelity: PASS

- **Text comparison.** I collapsed whitespace and compared the docstring and statement with
  `scan25/E/DraftE.lean` L235–261. The texts are identical up to `:= by`; only the proof body
  differs. The section `variable`s are the draft's six instance binders plus `n`, `𝔤` and `V`,
  unchanged. The namespace is `YangMillsGlobal.Proofs`, and the opens are the same as the draft's
  (`Filter MeasureTheory Set`, scoped `ContDiff ENNReal Topology`).
- **Exact-type check.** I wrote a scratch file importing the draft's imports (`System`, `TorusJet`)
  and the new module. In it, theorem `auditJ21_exact` restates the draft text verbatim and is proved
  by `exists_higgsRemainderNorm_le_of_system_bounds S hκ hκ' hr hκr hKsys`. The file also contains
  `example : @auditJ21_exact = @exists_higgsRemainderNorm_le_of_system_bounds := rfl`.
  `lake env lean` exited 0.
- **Quantifier order.** The order in the delivered statement is honest. In the proof, `c₁` and `K`
  are obtained (L806–811) from `k`, `kₕ` (which depend on `S`, `κ`, `r`) and
  `d = (1 + kₕ) + (Ksys + Ksys²)`. Only after that does it introduce `C₀`, `T` and the witnesses
  (L812). So `c₁` and `K` do not depend on `C₀`, `T` or the fields. The bound `c₁ ≤ 1` is genuine:
  `c₁ = 1/(1000·B³)` with `B ≥ 1`.

## 2. Repository rules: PASS

- **Forbidden constructs.** None appear: no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`,
  `extern`, `unsafe` or metaprogramming, and no `set_option` of any kind.
- **Module form.** The file has `module`, then `public import YangMillsGlobal.Deterministic.System`,
  then plain imports for the proof-only modules, then `public section`. It has a module docstring
  with content and the TeX lines L7059–7113. It defines nothing, so no `@[expose]` is needed. The
  longest line has 99 Unicode characters, and the file has 938 lines.
- **Draft-anchor imports.** The only `DRAFT_SORRY` anchors are `global_soft_v1` and
  `global_hard_v1`, out of 227 SEALED anchors and 2 DRAFT_SORRY. Their files and providers are
  `Frozen/Main/GlobalSoft`, `Frozen/Main/GlobalHard`, `Proofs.Main.GlobalSoft` and
  `Proofs.Main.GlobalHard`. The transitive project import closure has 339 modules. None of them is
  one of those four, and none contains the token `sorry`.
- **Checker output.**
  - `python3 scripts/lint_forbidden.py .`: `FORBIDDEN-LINT OK (819 files)`.
  - `python3 scripts/check_lean_modules.py --files YangMillsGlobal/Deterministic/HiggsRemainderClosing.lean`:
    `check_lean_modules: PASS (1 Lean files, 0 comparator configurations)`.
- **Plain compile.** `nice -n 5 lake env lean` on a scratch copy of the snapshot exited 0 with no
  diagnostics: no warnings and no linter output.

## 3. Soundness: PASS

The proof is kernel-checked (§5). Beyond that, I checked that the route is the reviewed one and
that no junk value carries the argument.

- **Startup.** `exists_higgsRemainderNorm_decay_of_finite_jets` (L598) is called with all three
  required finite norms, each derived rather than assumed:
  - `N_H` finite comes from the displayed `P` bound (`hPfin`, L847).
  - `N_L` finite comes from `exists_roughLinearHiggsContinuityNorm_le` and `R < ⊤` (L593).
  - `N_h` finite is the statement's own hypothesis.

  `M < ⊤` comes from the displayed `M` bound (L842), using `G < ⊤` from
  `deterministicBackground_losses_lt_top`, `A ≠ ⊤` from the `Lʳ` membership of `h₀`, and `R < ⊤`.
  `R < ⊤` comes from `c < ⊤`, since `c ≤ ofReal c₁`. With `c = G·(… + ofReal(T^{(1−κ)/2})·R)` and
  `G ≥ 1`, the multiplier `ofReal(T^{…}) ≠ 0` forces `R ≠ ⊤` (L834–841). This matches review
  item 7.

  `remainderRunning_bounds` turns the decay `D t^{1/2−κ}` into four facts:
  - `W` is continuous on `[0,T]`;
  - `W 0 = 0`;
  - the uniform zero trace;
  - `W t` dominates the value and the weighted gradient on `(0,t]`.

  Continuity at `0` is a genuine squeeze against `D t^δ` (L225–236). The value `W 0 = 0` is the
  empty-slab value of the norm, but it agrees with that limit, so no junk value is used.
  Continuity at `t > 0` holds because each running sup is continuous: the slab sup is the
  `ContinuousMap` sup norm (`remainderMixedTop_eq_iSup`, `remainderRunning_continuousOn`). Every
  `toReal` there is guarded by `hFin`, which comes from the decay bound.
- **Terminal forcing on each prefix.** For each `t` and each `b ∈ (0,t]`,
  `exists_higgsRemainderTerminalForcing_le` is applied with `T := b`, `M := N_C.toReal`,
  `P := kₕ·A.toReal`, `R := R.toReal` and `W := W t` (L665–692). Its pointwise inputs come from
  real sources, not from the statement:
  - The bound `‖C‖ ≤ N_C` comes from `deterministicContinuityNorm_compare_pointwise_jets`.
  - The bound `‖h‖ ≤ kₕ A s^{−1/r}` comes from `exists_largeHiggs_bounds_of_lp_trace`.
  - The bounds `‖L‖ ≤ R s^{−κ/2}` and `‖∇L‖ ≤ R s^{−(1+κ)/2}` come from
    `remainderRoughHiggs_pointwise_bounds`, using the uniqueness part of
    `exists_isCovHeatPropagation_with_estimate_of_roughEvolution` and the `min(t^a, 1)` weights,
    with `t ≤ T ≤ 1`.
  - The bounds on `w` come from the running-sup facts above.

  `remainderPrefixProfile_le` moves the profile from `b` to `T`. It is monotone because every
  exponent is nonnegative, given `1/r ≤ κ/2 < 1/4`. The forcing term matches the remainder
  equation: `hForceEq` identifies `higgsRemainderForce` with
  `G = F(H) − F(h)` via `H = h + L + w`. Finally `exists_scalar_zeroTrace_terminal_words_le`
  (with `m = 1`) and `W t ≤ 3Q` give the prefix inequality.
- **Scalar continuity argument.** `exists_remainderScalar_bound` closes with
  `remhiggsdet_closing_core`, taking `A = 0`, `p = 0` and `q = u + z`. Its smallness bounds are
  explicit: the linear coefficient is at most `1/10`, `B·Q ≤ 1/500` and `k(u+z) ≤ 1/1000`.
  - **Scaling.** The main proof multiplies `W` by `s = ℓ√T`, where `ℓ = 1 + 𝓕_{T,1}`.
    `remainderScaledSmallness` gives
    `a = ℓ(√T N_C + T N_C²) ≤ (Ksys + Ksys²) c²` and `sU + sZ ≤ (1 + kₕ) c`. It uses
    `ℓ ≤ G.toReal`, which holds because `1 + 𝓕₁ ≤ (1 + 𝓕₂)^{10} ≤ Gr·(…)` and `Gr ≥ 1`
    (the latter by `hC₀ : 0 ≤ C₀`).
  - **Homogeneity.** The cubic step uses `ℓT ≤ s² = ℓ²T` together with degree-3 homogeneity
    (L898–918). This is correct.
- **The case `R = 0`.** It is handled uniformly, not as a special branch:
  - `Z = R.toReal·T^{−κ/2} = 0`.
  - The rough carrier bounds give `L ≡ 0` on the positive slab.
  - `exists_remainderScalar_bound` proves `f ≤ K c² z + ε` for every `ε > 0`, via
    `le_of_forall_pos_le_add` with the threshold `Q = B c² z + η > 0`, `η = min(ε/4, c₁)`.

  So `f ≤ 0`, and the right side `0` is genuine. This is the review's "send the threshold to 0".
- **Junk values.**
  - **`toReal`.** Each `toReal` follows a finiteness proof. `W t` is covered by the decay bound
    (`hFin`), `c` by `hCfin`, `R`, `G`, `X`, `M`, `P` by the bounds above, and `A` by `hA`.
  - **The final conversion.** It goes through `hWN T`
    (`ofReal (W T) = higgsRemainderNorm …`), `ofReal_toReal` for `c` and `R`, `ofReal_pow`, and
    `neg_div` for `T^{−κ/2}`. No `⊤ * 0` case can arise, because `c` and `R` are finite.
  - **`rpow`.** Every `rpow` is taken at a positive base (`t ∈ Ioc 0 T`); the `t = 0` endpoint
    is handled separately.
  - **Other junk sources.** No real `iSup` of an unbounded family is used: the only real `iSup` is
    over a continuous function on the compact torus. No integrals appear in this file.
- **Unused hypotheses.** Every hypothesis of the delivered theorem is consumed:
  - `hB`, `hSol`, `hSplit`, `hh`, `hL` and `hhn`;
  - `hs`, which gives `c < ⊤` and `c ≤ c₁`;
  - `hM` and `hP`;
  - `hC₀`, which gives `Gr ≥ 1`;
  - `hKsys`, used only as `0 ≤ Ksys`;
  - `hκ`, `hκ'` and `hκr`.

  `hr : 4 ≤ r` is used only as `2 ≤ r` (Note 1).

## 4. Private helpers: PASS

All 12 helpers are `private`, have names distinct from any source anchor, and none is reported
as a source result. Each is either generic (sup-norm identities, the running-sup continuity, the
monotone profile, rpow unweighting, the scalar continuity lemma, scaled smallness) or an internal
conditional step.

The only conditional ones are `exists_remainderPrefix_bound` and
`remainderRoughHiggs_pointwise_bounds`. Their extra hypotheses (`X, R, M < ⊤`, finite `N_H`,
finite `N_h`, `R ≠ ⊤`) are finiteness conditions. The main proof discharges each of them from the
fixed statement's hypotheses, so nothing is smuggled into the source-facing statement.

`remainderBackground_divergence_bound` derives the divergence-of-curvature bound from the
background's finite `curvNorm` (`hB.2.2`). It assumes nothing.

## 5. Axioms: PASS

`#print axioms` reports `[propext, Classical.choice, Quot.sound]` for both
`YangMillsGlobal.Proofs.exists_higgsRemainderNorm_le_of_system_bounds` and the exact-type
restatement. No `sorryAx` appears, so every upstream lemma used is proved.

## Notes (non-blocking)

1. `hr : 4 ≤ r` from the fixed statement is used only as `2 ≤ r`, by `linarith`. The helpers need
   only `2 ≤ r`, and the terminal-forcing lemma only `1 ≤ r`. The statement is fixed and reviewed,
   so I recommend no change. The bound is stronger than this proof requires.
2. `W 0 = 0` is the norm's value on the empty slab `Ioc 0 0`. Here it is harmless because
   continuity at `0` is proved from the genuine decay `D t^{1/2−κ}`. Consumers should not read
   `higgsRemainderNorm S 0 …` as a trace statement.
3. `hKsys : 0 < Ksys` is used only as `0 ≤ Ksys`. This is harmless and part of the fixed statement.
4. The private helpers have no docstrings. This is style only, since no rule or linter requires
   them for private declarations.

## Commands run

All Lean processes ran one at a time.

- `diff` of the snapshot against the live file: identical.
- Whitespace-collapsed `diff` of the draft and delivered statements: identical up to the proof body.
- A Python import-closure scan of the new module: 339 project modules, none of them a draft
  anchor or provider, and none containing `sorry`.
- `python3 scripts/lint_forbidden.py .`: OK.
- `python3 scripts/check_lean_modules.py --files YangMillsGlobal/Deterministic/HiggsRemainderClosing.lean`:
  PASS.
- `nice -n 5 lake env lean …/audit-J21-scratch/ExactJ21.lean`: exit 0, standard axioms only.
- `nice -n 5 lake env lean …/audit-J21-scratch/SnapJ21.lean` (a copy of the snapshot): exit 0, no
  diagnostics.

The scratch directory `jobs/audit-J21-scratch/` was deleted afterwards.

---

# Audit J22: `Proofs.largeHiggs_eqOn` (issue #103)

Auditor: independent Claude auditor (Opus 5.5). I did not write the file.
Object: snapshot `scratchpad/jobs/snap-W31/LargeHiggsUniqueness.lean` (248 lines). It is
byte-identical to the live `mathlib_project/YangMillsGlobal/Deterministic/LargeHiggsUniqueness.lean`
(`diff` is empty).

**Verdict: PASS WITH NOTES.** No finding blocks landing. The notes are informational.

## 1. Statement fidelity

- The theorem header in the snapshot, from `theorem largeHiggs_eqOn` through `:= by`, is
  **byte-identical** to G1 in `scan30/H/review/Reviewed.lean`. The `diff` of the two extracts is
  empty.
- The docstring differs only by the added first line `Internal (L6747–6749, L7310, L7524).`.
  The namespace is `YangMillsGlobal.Proofs`, not `Section5Draft`, as briefed.
- I wrote a scratch file that imports the module and states the reviewed G1 text verbatim as an
  `example`, with the term `YangMillsGlobal.Proofs.largeHiggs_eqOn S`. It compiled with exit 0.
- `#print YangMillsGlobal.IsLargeHiggs` gives the landed body from
  `Deterministic/System.lean:106`. It is
  `IsClassicalSolOn (deterministicHiggsOperator … − higgsCube) (Ioc 0 T) h ∧ HasLpInitialTrace r T h h₀`.
  This matches the text in Reviewed.lean (D1). `System.lean` sits under `@[expose] public section`.
- The operator matches L6748: (∂_t − Δ_{B+C}) h = −(∇_B^j C_j) h − |h|²h.

## 2. Rules

- The forbidden-construct grep over the file (sorry/admit/axiom/…/set_option) finds nothing.
  `python3 scripts/lint_forbidden.py` prints `FORBIDDEN-LINT OK (819 files)`.
- Module form is correct: `module` comes first, then `public import` for System, KappaOf and ROf,
  then plain `import` for the proof-only modules, then `public section`.
  `python3 scripts/check_lean_modules.py --files …` prints PASS. There are no definitions, so no
  `@[expose]` is needed.
- No line exceeds 100 characters (checked by byte length, an upper bound). The file has 248 lines,
  under 1500.
- Imports: the only DRAFT_SORRY anchors are `global_soft_v1` and `global_hard_v1`, with providers
  `Proofs.Main.GlobalSoft` and `Proofs.Main.GlobalHard`. Only the `Frozen/Main/*` and
  `Proofs/Main/*` files themselves import them. Nothing in this file's import tree does.
  `HiggsEvolution` and `KernelUniqueness` are committed, landed modules.

## 3. Soundness

- **Compilation.** A scratch copy of the snapshot compiled with `lake env lean`, exit 0, no
  diagnostics. I confirmed that the copy really elaborates by appending a deliberately false
  `example`, which raised the expected error. The module's `.olean` (16:13:32) is newer than its
  source (16:13:22).
- **Skewness.** `hzero` gives ⟨w, ρ_*(div) w⟩ = 0 from `YMHSetting.inner_rhoStar_left`. That is a
  landed theorem derived from the setting through the exponential curve; it is not a hypothesis.
- **Covariant integration by parts.** This uses the landed `integral_inner_covLap_nonpos`
  (`Heat/KernelUniqueness.lean:131`). Its only inputs are action skewness, `ContDiff 1` of A∘π and
  `ContDiff 2` of u∘π.
  - A = B t + C t is smooth at positive times by real fields of the frozen definitions:
    `hB.1.2.1.1` is the ContDiffOn field of `IsYMFlowOn` inside `IsYMFlowFrom`, and `hC.2.1.1` is
    the ContDiffOn field of the C-equation in `IsDeterministicSystemSol`.
  - w(t) is smooth from the `IsClassicalSolOn` fields of h and h′.
  - The linearity step `covLap_sub_of_contDiff` is used with these smoothness facts.
- **Monotonicity.** `inner_higgsCube_sub_nonneg` proves ⟨|u|²u − |v|²v, u − v⟩ ≥ 0 by `nlinarith`,
  using the hint (|u|² + |v|²)|u − v|² ≥ 0. It is kernel-checked. The identity is the standard one.
- **Derivative of ∫|w|².**
  - The pointwise `HasDerivAt` is built from the two classical-solution derivative fields at
    t ∈ interior (Ioc 0 T) = Ioo 0 T.
  - Differentiation under the integral uses the landed `hasDerivAt_torus_integral_rpow_of_contDiffOn`
    with q = 1, on Ioo 0 T × univ.
  - Continuity on Ioc 0 T uses `continuousOn_torus_integral`.
  - Integrability of the two inner-product integrands follows from continuity on the compact torus
    (`integrable_torus_of_continuous`). Nothing is assumed.
  - The totalised `deriv` in the integrand is rewritten through `.deriv` of a proved `HasDerivAt`,
    so it is never a junk value.
  - `antitoneOn_of_deriv_nonpos` gets continuity, interior differentiability and deriv ≤ 0, each
    proved.
- **Zero initial L² difference.**
  - The triangle inequality in ℝ≥0∞ gives `eLpNorm (h t − h′ t) q → 0` with q = ofReal r ≥ 2.
  - The finite-measure comparison L^q → L² on Torus2 uses the factor μ(univ)^{1/2 − 1/q}, which is
    shown ≠ ⊤.
  - The limit then passes through `toReal`. The limit is 0 ≠ ⊤, so `ENNReal.tendsto_toReal`
    applies honestly.
  - It is identified with the Bochner integral only at t ∈ Ioc 0 T, where `MemLp … 2` holds
    because the difference is continuous on a compact space.
  - `rOf ϰ = ϰ^(−128) ≥ 2` is proved for 0 < ϰ < 1/2, from ϰ^128 ≤ ϰ ≤ 1/2. The restriction is a
    legitimate choice inside `∀ᶠ ϰ in 𝓝[>] 0`.
  - The `NeBot` instance on 𝓝[Ioc 0 T] 0 comes from 0 < T.
- **Junk values.**
  - No `⊤ * 0`: the only product is `eLpNorm · M` with M ≠ ⊤.
  - No `toReal ⊤`: the `toReal` is applied only to a limit of 0 and to `MemLp` norms.
  - No unproved integrability.
  - The last step uses `integral_eq_zero_iff_of_nonneg` with proved integrability, then
    `Continuous.ae_eq_iff_eq`, which needs IsOpenPosMeasure on Torus2. That instance resolved.
- **Unused hypotheses.** The worker's account is honest.
  - `T ≤ 1` is introduced as `_`.
  - The `MemLp h₀` component of `HasLpInitialTrace` is never used; only `.2.2`, the convergence,
    is. That is mathematically right: only the differences h − h₀ and h′ − h₀ matter, and their
    eLpNorm is defined without integrability.
  - Of `IsDeterministicBackground` and `IsDeterministicSystemSol`, only the positive-time
    smoothness of B and C is used. The curvature bounds, the H-equation and the traces of C and H
    are unused, as are the binders H, H₀ and B₀.
  - All of these belong to the reviewed statement. Extra premises only weaken the theorem, so none
    is smuggled in.

## 4. Private helpers

There are four `private theorem`s:
- `tendsto_largeHiggs_difference_energy`
- `inner_higgsCube_sub_nonneg`
- `hasDerivAt_largeHiggs_difference_sq`
- `antitoneOn_largeHiggs_difference_energy`

Each is an internal step of the energy argument and has a distinct name. Their extra hypotheses
(the trace limits, continuity, `hA` smoothness of B + C) are all discharged inside
`largeHiggs_eqOn` from its own premises. None restates a source result.

## 5. Axioms

`#print axioms YangMillsGlobal.Proofs.largeHiggs_eqOn` gives
`[propext, Classical.choice, Quot.sound]`. The same holds for the imported helpers
`integral_inner_covLap_nonpos` and `hasDerivAt_torus_integral_rpow_of_contDiffOn`.

## Findings

1. (PASS) The statement is byte-identical to the reviewed G1, apart from the docstring prefix and
   the namespace. The exact-type `example` compiles, and `IsLargeHiggs` is the landed
   `System.lean` definition.
2. (PASS) Forbidden constructs, `set_option`, module form, line length, file length and
   DRAFT_SORRY imports are all clean.
3. (PASS) The energy argument is complete and every analytic side condition is proved. Its parts
   are skewness, covariant integration by parts, cubic monotonicity, differentiation under the
   integral, the antitone argument, the Lʳ → L² trace with r ≥ 2, and the continuity / a.e.
   argument. No junk value is exploited.
4. (NOTE) The unused premises are as the worker reports: `T ≤ 1`, the `MemLp h₀` witnesses, and
   everything of the background and system hypotheses except the positive-time smoothness of B
   and C. This is honest and harmless.
5. (PASS) The four private helpers are internal and contain no source statement in disguise.
6. (PASS) Axioms are standard only.
7. (NOTE) The working tree has uncommitted edits to `scripts/check_lean_modules.py`,
   `check_frozen_anchors.py` and `test_guards.py`, which are not part of J22. My
   `check_lean_modules` PASS ran on that modified version. The landing gate should re-run on the
   committed scripts.
8. (NOTE) Uniqueness is meaningful only if `IsLargeHiggs` is satisfiable. That is the job of the
   separate `exists_largeHiggs`, which is being proved concurrently and is outside this audit.

Commands run (one Lean process at a time):
- `nice -n 5 lake env lean` on the audit scratch file: exit 0.
- `nice -n 5 lake env lean` on a copy of the snapshot: exit 0, then the deliberate-error probe.
- `python3 scripts/check_lean_modules.py --files …`: PASS.
- `python3 scripts/lint_forbidden.py`: OK.

I deleted the scratch files and the scratch directory. I edited nothing in the repository.
