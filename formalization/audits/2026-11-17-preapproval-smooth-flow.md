# Independent pre-approval audit: Yang–Mills flow from smooth initial data (Stream A, last layer)

Date: 2026-11-17. Auditor: independent Claude Opus 5.5 sub-agent, not the candidate author
(`lean-statement-audit` method). Read-only: nothing in the repository was edited. Scratch
directory `mktemp -d` (Lean probe files deleted after use).

Candidate: `formalization/candidates/SmoothFlow.lean.txt` (UNAPPROVED).
SHA256 `5a99ebdb44a0beb1a7024290a3842a2feb1f2ea66807c41dca17d300e9a4156d`: recomputed, matches.
Source: `Yang-Mills_Global.tex` SHA256 `ab21a814…6b7c`: recomputed, matches the pin.
Rulings read: R-012, R-013 (via frozen headers), R-014, R-021, R-022 (9), (10), R-023.

**Verdict: PASS WITH NOTES. No BLOCKING findings, no FIX REQUIRED findings, EXCESS = 0.**

```text
DECLARATION_FIDELITY: PASS (both declarations)
DRAFT_ALLOWLIST: PASS (only the theorem body is `sorry`; the definition is sorry-free)
PROOF_STATUS: FROZEN_UNPROVED (once frozen as DRAFT_SORRY)
```

| Declaration | Verdict |
|---|---|
| `IsSmoothYMFlowFrom` | PASS WITH NOTES (F1, F2) |
| `existsUnique_isSmoothYMFlowFrom` | PASS WITH NOTES (F1); statement judged TRUE |

Definition lines for `IsSmoothYMFlowFrom` (literal predicate transcribing the defining property
of B⁺; per R-014 the object "the flow" is not exported via choice):

```text
BODY_MATCH: OK
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL (the paired ∃-and-uniqueness theorem is the second declaration)
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A (no choice; consumers quantify over witnesses, R-022 (9) pattern)
DEFINITION_VERDICT: PASS
```

## 1. Source reconstruction (independent)

- L1095–1099 (`e:YMHF`): the Yang–Mills gradient flow is a solution of ∂_t B = −∇_B^* F_B.
  L1101: global well-posedness in d = 2 by [Rad92].
- L1976: "B⁺_{m+1} is the Yang–Mills gradient flow with initial data A⁺(t_m)".
- L1986–1998 (`main:def-time-scales`): A⁺ : 𝕋² → 𝔤² a *smooth* connection one-form (L1987);
  T^{(2)}(A⁺) = inf{t > 0 : 2‖∇^*_{B⁺}F_{B⁺}‖²_{L²_{t,x}([0,t])} ≥ ϑ t^{−1} log(t^{−1})} (L1995),
  "B⁺ is the Yang–Mills gradient flow starting from A⁺" (**L1997**). The infimum ranges over all
  t > 0 and the L² norm is over [0, t], so B⁺ is needed on [0, t] for arbitrary t > 0, i.e. on
  [0, ∞) (in fact only t ≤ 1 matters, see F6, but R-023 (a) fixes [0, ∞)).
- L13363–13373 (`defn:covariant_Holder_global`): "Let A⁺ be some smooth connection" (L13365);
  ∇^{(m)}_{Ψ_s(A⁺)} (first at **L13367**, again L13371), s ∈ (0, (T^{(1)} ∧ T^{(2)})(A⁺)].
- R-022 (10), R-023 (2): Ψ_s(A⁺) = B⁺(s). R-023 (3): B⁺ is smooth on [0, ∞) × 𝕋², as a predicate
  plus existence-and-uniqueness theorem (R-014). R-021 (4): ∃!-theorems state existence and
  uniqueness on the domain, no junk values.

Premises: A⁺ smooth (the only one). Conclusion: there is a flow B⁺, smooth on [0, ∞) × 𝕋², solving
`e:YMHF`, with B⁺(0) = A⁺, and it is unique (definite article). No constants, no quantifier
alternation beyond ∃ then ∀∀.

## 2. Fidelity of `IsSmoothYMFlowFrom`

Elaborated body (`#print`): `IsYMFlowOn S (Set.Ici 0) B ∧ B 0 = A`, with frozen
`IsYMFlowOn S I B := ContDiffOn ℝ (⊤ : ℕ∞) (fun q => B q.1 (torusProj q.2)) (I ×ˢ univ) ∧
∀ t ∈ interior I, ∀ x, HasDerivAt (fun s => B s x) (−covDivCurvature S (B t) x) t`.

- **Smoothness up to t = 0.** `ContDiffOn ℝ ∞` on the closed half-space [0, ∞) × ℝ² (through the
  covering map, the repository-wide convention also used by `IsClassicalSolOn`, `TestFunctions`,
  `IsSmoothGauge`). The set is convex with nonempty interior, hence `UniqueDiffOn` (probe P7), so
  `ContDiffOn` is the canonical "all within-derivatives exist and are continuous up to t = 0"
  notion (equivalently, by Seeley extension, B extends smoothly across t = 0). The order is
  `((⊤ : ℕ∞) : WithTop ℕ∞)` = C^∞, not ω (analytic) (probe P7). This is exactly R-023 (3).
- **Equation.** Required on `interior (Ici 0) = Ioi 0` (probe P5 via `interior_Ici`). At t = 0 it
  holds automatically: the one-sided time derivative of a C^∞-up-to-boundary B at 0 is the limit of
  ∂_t B(t) = −∇^*_{B(t)}F_{B(t)} as t ↓ 0, and the right side is continuous up to t = 0 since it
  involves only spatial derivatives of B of order ≤ 2. So no information is lost.
- **Initial datum.** `B 0 = A` is pointwise equality of functions 𝕋² → 𝔤², meaningful since B is
  continuous up to t = 0 (no distributional limit is needed for smooth data, unlike
  `IsYMFlowFrom`, R-022 (5)).
- **Sign/indices** of the equation are those of the frozen `IsYMFlowOn`/`covDivCurvature`
  (approved A-003): (∇^*F)_i = −Σ_j ∇_j F_{ji}, so ∂_t B_i = Σ_j ∇_j F_{ji}, the parabolic (in the
  transverse directions) sign. Not re-audited beyond this sanity check.
- **Values for t < 0** are unconstrained; hence the uniqueness conclusion is (correctly) restricted
  to `Set.Ici 0` and `∃!` is (correctly) not used.
- **Non-degeneracy probes.** Not vacuous: `IsSmoothYMFlowFrom S 0 (fun _ _ => 0)` for every `S`
  (P4; `covDivCurvature` of the zero connection is 0 by `simp`). Not trivially true: for any
  `c ≠ 0` the smooth curve B(t) = t • c is not a flow from 0 (P6; via the homogeneity
  `covDivCurvature S (fun _ => t • c) x = t³ • covDivCurvature S (fun _ => c) x` and comparing
  t = 1, 2). Not unsatisfiable for smooth data (truth argument, §3).

## 3. The theorem `existsUnique_isSmoothYMFlowFrom`

### Five-bin table (every binder, expanded)

| # | Binder | Kind | Bin | Citation |
|---|---|---|---|---|
| 1 | `{n : ℕ}` | implicit | TYPING | Setting 1.1, G ≤ O(n) (R-012) |
| 2 | `{𝔤 : Type*}` | implicit | TYPING | Lie algebra carrier, L965–974 |
| 3 | `{V : Type*}` | implicit | TYPING | Higgs target, needed only to form `YMHSetting` |
| 4–6 | `[NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]` | instance | TYPING | Setting 1.1 (ii) |
| 7–9 | `[NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]` | instance | TYPING | Setting 1.1 (iii) |
| 10 | `(S : YMHSetting n 𝔤 V)` | explicit | STANDING | Setting 1.1 (L965–974), frozen `ymhSetting_v1` (A-003); fields are items (i)–(iv) only, no proof steps or estimates |
| 11 | `{A : Torus2 → OneFormVal 𝔤}` | implicit | TYPING | A⁺ : 𝕋² → 𝔤² (L1987; one-form carrier L2601) |
| 12 | `(hA : ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj))` | explicit | SOURCE | "smooth connection one-form" L1987; "some smooth connection" L13365 |

Counts: **SOURCE 1, STANDING 1, TYPING 10, RULED 0, EXCESS 0.** (R-023 (3) shapes the
conclusion's domain [0, ∞), not a binder.)

`hA` is not merely legitimate but *necessary*: the predicate implies it (probe P3:
`IsSmoothYMFlowFrom S A B → ContDiff ℝ ⊤ (A ∘ torusProj)`, by composing the `ContDiffOn` with
x ↦ (0, x)). Without it the existence part would be false. It is the same smoothness convention
as the frozen `TestFunctions`/`IsGaugeActionConn`. No estimate, gauge, or regularity bridge is
assumed.

Conclusion structure: `(∃ B, P B) ∧ ∀ B B', P B → P B' → ∀ t ∈ Ici 0, B t = B' t` — the same
shape as the frozen `existsUnique_isCovHeatPropagation` (R-021 (4), "on the domain"). The
exact-type probe P2 (independently reconstructed, with `IsYMFlowOn` unfolded and the equation
stated on `Ioi 0`) is inhabited by the candidate export.

### Truth: judged TRUE

Setting: G is a closed connected subgroup of O(n), hence a compact connected Lie group; `ι`
identifies 𝔤 with Lie(G) (`mem_range_ι`) and `bracket` with the matrix commutator
(`ι_bracket`, `ι_injective`), so `bracket` is a genuine Lie bracket of a compact Lie algebra;
`inner_Ad` makes the inner product Ad-invariant (hence ad skew), so the YM energy ½‖F‖²_{L²} is
the relevant Lyapunov functional. The bundle over 𝕋² is trivial, connections are 𝔤²-valued
functions, and gauge-theoretic structure is not used in the statement. Degenerate S (n = 0, or
𝔤 = 0) are harmless: then all one-forms are 0 / the flow is linear.

- **Existence.** Råde (1992, J. reine angew. Math. 431) proves global existence and uniqueness of
  the YM flow ∂_t A = −d_A^*F_A (no DeTurck term) on compact 2- and 3-manifolds for compact G with
  H¹ initial data, the solution being smooth for t > 0. Smooth data are H¹. Smoothness up to t = 0
  for smooth data is standard: solve the strictly parabolic DeTurck-modified flow
  ∂_t Ã = −d_Ã^*F_Ã − d_Ã d_Ã^*(Ã − A⁺) (smooth up to t = 0, no compatibility conditions on a
  closed manifold), then undo the gauge by the ODE ∂_t g·g⁻¹ = (d_Ã^*(Ã − A⁺)-term), g(0) = 1,
  whose coefficients are smooth up to t = 0; the global solution is then smooth on [0, ∞) × 𝕋²
  (positive-time smoothness from Råde on every [t₀, ∞) together with this near t = 0).
- **Uniqueness among smooth solutions**, despite the gauge degeneracy of the unmodified flow:
  local uniqueness at any t₀ ≥ 0 with smooth common datum (the standard Donaldson/DeTurck
  argument, also the one used by the source at L6601–6617): for each smooth solution B on
  [t₀, t₀ + δ], solve the (parabolic, short-time solvable) equation for a gauge h putting B into
  DeTurck gauge, h(t₀) = 1; the gauged flows of B and B′ solve the same strictly parabolic DeTurck
  flow with the same datum, hence coincide; then h, h′ solve the same ODE in t (coefficients
  determined by the common gauged flow) with h(t₀) = h′(t₀) = 1, so h = h′ and B = B′ on
  [t₀, t₀ + δ]. The set {t ≥ 0 : B = B′ on [0, t]} is then nonempty, closed (continuity) and open
  in [0, ∞) (local uniqueness at its supremum), so B = B′ on [0, ∞). The source itself calls
  "uniqueness of the Yang–Mills gradient flow from smooth initial data … classical [Rad92]"
  (L6601, L6617). Sanity check in the abelian case: ∂_t A = −d^*dA; the exact Hodge part is
  constant, the coexact part solves the heat equation, so the solution is unique.
- **Scope.** Uniqueness on `Set.Ici 0` is the maximal meaningful scope (values at t < 0 are not
  constrained by the predicate). Existence on [0, ∞) (rather than a finite horizon) is what the
  infimum in T^{(2)} reads and is R-023 (a); it is true in d = 2 (no finite-time blow-up).

## 4. Consumption

- **Witness / ∀ pattern (R-022 (9)).** Later statements can take `B` with
  `hB : IsSmoothYMFlowFrom S A⁺ B` (or quantify ∀ B, IsSmoothYMFlowFrom S A⁺ B → …) and supply
  existence from the theorem; any quantity that reads B only on [0, ∞) — T^{(2)} (on [0, t]),
  Ψ_s(A⁺) = B(s) for s ∈ (0, T], Dec_{m+1} — is independent of the witness by the uniqueness
  clause. No definition should `Classical.choose` from this theorem while it is DRAFT.
- **Global covariant Hölder norms.** `covHolderNorm act κ α T B v₀` /
  `covHolderNormCurv S act κ α T B u₀` with `B := B⁺` and `T := (T^{(1)} ∧ T^{(2)})(A⁺, 0)`
  match L13367/L13371 (∇_{Ψ_s(A⁺)} = `covD act (B s)`, e^{sΔ_{A⁺}} relative to the flow B⁺,
  R-021 (1)). To read the ⨅ as "the" norm one uses the frozen propagator ∃!-theorems, whose
  premises on B follow from the predicate: `hB : IsYMFlowOn S (Ioc 0 T) B` is derived in probe P8;
  `hF`, `hDF` follow from boundedness of F_B, ∇^*F_B on the compact [0, T] × 𝕋²; `hBcont` needs a
  library lemma "smooth on [0, T] × 𝕋² ⇒ continuous [0, T] → 𝒞^{−κ}_x (as `TestDual`)". These are
  proof obligations for Stream B, not statement gaps.
- **T^{(2)}** is well posed with the witness: for t ≥ 1 the right side ϑ t⁻¹ log t⁻¹ ≤ 0, so the
  set contains [1, ∞) and T^{(2)} ≤ 1; for small t the left side is O(t) while the right side → ∞,
  so T^{(2)} > 0. ∇^*F_{B⁺} is continuous on [0, t] × 𝕋², so the L²_{t,x} norm is finite.
- **Dec_{m+1}** (L1971, L1976) uses B⁺_{m+1} started at time t_m from the random A⁺(t_m): the
  consumer must time-shift (B⁺_{m+1}(t) = B(t − t_m) with `IsSmoothYMFlowFrom S (A⁺(t_m)) B`), and
  measurability in ω of quantities built from the witness is a later proof obligation (F4).

No missing piece in this layer for these uses. See F3 for an adjacent convention issue in T^{(1)}.

## 5. Elaboration

From `mathlib_project/`: `nice -n 5 lake env lean <scratch>/SmoothFlow.lean` on a byte-identical
copy (sha256 re-verified `5a99ebdb…156d`): exactly one diagnostic,
`39:8: warning: declaration uses 'sorry'` (the theorem). Probe file (candidate verbatim + probes
P1–P8 with real proofs): only the candidate's `sorry` warning and one unused-simp-argument linter
note in a probe.

`#check @existsUnique_isSmoothYMFlowFrom` :
`∀ {n} {𝔤} {V} [6 instances] (S : YMHSetting n 𝔤 V) {A : Torus2 → OneFormVal 𝔤},
ContDiff ℝ (↑⊤) (A ∘ torusProj) → (∃ B, IsSmoothYMFlowFrom S A B) ∧ ∀ (B B' : ℝ → Torus2 →
OneFormVal 𝔤), IsSmoothYMFlowFrom S A B → IsSmoothYMFlowFrom S A B' → ∀ t ∈ Set.Ici 0, B t = B' t`.

Allowlist: no `axiom`/`opaque`/`set_option`/metaprogramming; imports
(`Mathlib.Analysis.Calculus.ContDiff.Defs`, `Frozen.Setting.IsYMFlowOn`, `Frozen.Setting.TorusProj`)
are all frozen/root-closure modules; no DRAFT anchor imported (rule 4); `module`, `public import`,
`@[expose] public section` present (rule 5).

## Findings

- **F1 (Low, NOTE — recommend fixing before approval, since frozen docstrings are permanent).**
  Line citations are off by one: "B⁺ … starting from A⁺" is at **L1997**, not L1996 (L1996 is
  `\end{equation}`), in both the module header and both docstrings; Ψ_s(A⁺) first appears at
  **L13367**, not L13366 (L13366 is `\begin{equ}`). R-023's own text also says L1996; the
  orchestrator may want to correct the record there too. L1095–1099, L1976, L13363–13373 are
  correct.
- **F2 (Low, NOTE).** The smoothness class is smooth *up to* t = 0 (R-023 (3)). Uniqueness is
  therefore asserted only within that class; a consumer who obtains a flow from another
  construction (e.g. the rough-data theory applied to smooth A⁺, smooth only on (0, T] and
  continuous at 0) must prove smoothness at t = 0 before identifying it with B⁺. True for smooth
  data, so harmless; just a proof obligation to anticipate.
- **F3 (Medium, NOTE for Stream B, not this candidate).** T^{(1)} (L1990) contains
  ϑ‖F_{A⁺}‖_{L²}^{−1} log(‖F_{A⁺}‖ ∨ 2); for a flat A⁺ (F = 0, e.g. A⁺ = 0, the non-vacuity
  example P4) the source value is +∞ and the term drops out of the minimum, exactly as R-023 (1)
  rules for ‖Φ⁺‖^{−γ₀}. Lean's `(0 : ℝ)⁻¹ = 0` would make T^{(1)} = 0 and the global-norm horizon
  degenerate. The time-scale layer needs the same "drops out" treatment (ask the authors to extend
  R-023 (1) or record it in the time-scale ruling).
- **F4 (Low, NOTE, consumption).** Dec_{m+1} needs a time shift of the witness and ω-measurability
  of witness-built quantities (cf. F4 of the 2026-11-16 audit); `hBcont` for B⁺ needs a
  smooth-to-𝒞^{−κ} continuity lemma. Proof obligations only.
- **F5 (Low, NOTE, style).** `open scoped Topology ENNReal` is unused — drop it. The explicit
  imports `ContDiff.Defs` and `TorusProj` are re-exported by `IsYMFlowOn`; keeping them as explicit
  interface imports is acceptable. At freeze: replace the "Draft … (UNAPPROVED)" header with the
  frozen header/anchor comment and split into two modules (one declaration each), the theorem
  module importing the definition module. Names follow the repository/Mathlib convention
  (`IsSmoothYMFlowFrom` ~ `IsYMFlowFrom`; `existsUnique_isSmoothYMFlowFrom` ~
  `existsUnique_isCovHeatPropagation`).
- **F6 (Info).** Only t ≤ 1 is ever read by T^{(2)} (the set contains [1, ∞)); global existence on
  [0, ∞) is stronger than needed but true and per R-023 (a). R-023's GitHub trace is recorded as
  "pending" (R-017) — to be completed before freezing.

## Probes (scratch, deleted)

P1 `#print`/`#check`; P2 exact reconstructed type (equation on `Ioi 0`, `IsYMFlowOn` unfolded)
inhabited by the export; P3 predicate ⇒ `ContDiff ℝ ⊤ (A ∘ torusProj)` (hA necessary);
P4 non-vacuity `IsSmoothYMFlowFrom S 0 (fun _ _ => 0)`; P5 the equation is forced at every t > 0;
P6 `¬ IsSmoothYMFlowFrom S 0 (fun t _ => t • c)` for c ≠ 0 (via t³-homogeneity of
`covDivCurvature` on constant connections); P7 `UniqueDiffOn ℝ (Ici 0 ×ˢ univ)` and
`((⊤ : ℕ∞) : WithTop ℕ∞) ≠ ⊤` (C^∞, not ω); P8 predicate ⇒ `IsYMFlowOn S (Ioc 0 T) B` (the `hB`
premise of the frozen propagator theorems). All with real proofs; the only `sorry` is the
candidate's theorem body.
