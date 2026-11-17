# Independent pre-approval audit: the gauge-invariant norm ‖·‖_{cov,−κ} (Stream D)

Date: 2026-11-17. Auditor: independent Claude Opus 5.5 sub-agent, not the candidate author
(`lean-statement-audit` method). Read-only: nothing in the repository was edited. Scratch
directory from `mktemp -d`; Lean probe files deleted after use.

Candidate: `formalization/candidates/GaugeInvNorm.lean.txt` (UNAPPROVED).
SHA256 `a97937c1dfb9e173c29813df6f4a54dd14cb4ae3e763e9c6fe0a59b61c406b0d`: recomputed, matches.
Source: `Yang-Mills_Global.tex` SHA256 `ab21a814…6b7c`: recomputed, matches the pin.
Rulings read: R-014, R-021, R-022, R-024 (and A-007, A-008, A-009 for the frozen API).

**Verdict: BLOCKING. One BLOCKING finding (F1): the body of `gaugeInvNormOf` does not parse
as the source formula, because the `⨆ x, …` bodies extend to the right. The fix is mechanical
(three pairs of parentheses, given below, checked to elaborate and to match the source by `rfl`).
Everything else passes: EXCESS = 0, the theorem is judged TRUE, and the witness design is
faithful to R-024. A delta re-audit of the corrected draft (probe P1 below) suffices.**

```text
DECLARATION_FIDELITY: FAIL (gaugeInvNormOf body, F1); PASS for covDTwoForm,
                      IsGaugeInvNormWitness, gaugeInvNorm (modulo F1) and gaugeInvNorm_wellDefined
DRAFT_ALLOWLIST: PASS (the only `sorry` is the theorem body; definitions sorry-free)
PROOF_STATUS: FROZEN_UNPROVED (once frozen as DRAFT_SORRY)
```

| Declaration | Verdict |
|---|---|
| `covDTwoForm` | PASS |
| `IsGaugeInvNormWitness` | PASS WITH NOTES (F3) |
| `gaugeInvNormOf` | **FAIL (F1, BLOCKING)**; PASS once F1's fix is applied |
| `gaugeInvNorm` | PASS (inherits F1 through `gaugeInvNormOf`) |
| `gaugeInvNorm_wellDefined` | PASS WITH NOTES; EXCESS 0; statement judged TRUE (true for either parse) |

Definition lines for `gaugeInvNormOf` / `gaugeInvNorm` (literal definition `main:eq-invnorm`,
infimum over witnesses per R-024 (2); no choice):

```text
BODY_MATCH: FAIL (F1)
PUBLIC_CARRIER: OK (ℝ≥0∞, ⊤ when no witness, R-024 (2))
WELL_DEFINEDNESS: N/A_LITERAL (independence of the witness is the paired theorem, R-024 (3))
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A (no choice: an infimum over all witnesses)
DEFINITION_VERDICT: FAIL (until F1 is fixed)
```

## 1. Source reconstruction (independent)

- `main:def-invnorm` (L1928–1933; L1927 is blank): A₀ ∈ 𝒞^{−κ}_x(𝕋², 𝔤²), Φ₀ ∈ 𝒞^{−κ}_x(𝕋², V).
  Choose T > 0, g ∈ 𝒢_{1−κ} with g•(A₀, Φ₀) ∈ ℐ_T; by the remark also ∈ ℐ_1; B ∈ C⁰_t𝒞^{−κ}_x([0,1])
  ∩ C^∞((0,1] × 𝕋²) the YM flow, B(0) = g•A₀; Ψ solves (∂_s − Δ_{B(s)})Ψ = 0, Ψ(0) = g•Φ₀.
- `main:eq-invnorm` (L1931):
  sup_{s∈(0,1]} s^{κ/2} ( s^{1/2}‖F_B(s)‖_{L^∞} + s‖∇_B F_B(s)‖_{L^∞} + ‖Ψ(s)‖_{L^∞} ).
- L1935–1936: the norm is well defined by `lemma:invnorm-well-def`; a 𝒢_{1−κ} gauge allowing a
  (unique) YM flow always exists, and the value does not depend on the choice.
- `notation:higher-derivatives` (L2540–2545): ‖∇_A Φ‖ = Σ_i ‖∇_{A,i} Φ‖ (R-024 (1)).
- `notation:norms-forms` (L2598–2609): two-form norm |Q|² = ½ Σ_{ij} |Q_{ij}|² (L2606–2607).
- `lemma:invnorm-well-def` (statement L6622–6624, proof L6625–6660): existence of T, g with
  g•(A₀, Φ₀) ∈ ℐ_T; for two such (T_i, g_i), g₁g₂⁻¹ is smooth, B₁ = (g₁g₂⁻¹)•B₂, Ψ₁ = (g₁g₂⁻¹)•Ψ₂,
  hence the value of `main:eq-invnorm` agrees.
- `remark:initial-class-time` (L1662–1676): ℐ_T = ℐ_1 for T ∈ (0, 1] (Råde; linear heat equation).
- Consumer `thm:global_soft` (iii) (L1952–1958): sup_t E[‖(A(t), Φ(t))‖^p_{cov,−κ}] ≤ C, p ≥ 1.

## 2. Fidelity of the definitions

### `covDTwoForm` — PASS
`fun j k => covD act A i (fun y => Q y j k) x` = (∇_{A,i}Q)_{jk} = ∂_i Q_{jk} + act(A_i) Q_{jk},
componentwise, exactly parallel to the frozen `covDOneForm` (R-022 (2)). Used with
`act = S.bracket` (ad), the same convention as the frozen `covDivCurvature`. The elaborated signature (`#check`) carries only
`[NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]` and the E instances; no unused instances.

### `IsGaugeInvNormWitness` — PASS WITH NOTES
Body: `IsGaugeActionConn S κ g A₀ A ∧ IsGaugeActionHiggs S κ g Φ₀ Φ ∧ InitialClass S κ 1 A Φ ∧
IsInitialClassFlow S κ 1 A B ∧ IsCovHeatPropagation (coeLM ∘ ρ_*) κ 1 B Φ Ψ`.

- g ∈ 𝒢_{1−κ} and A₀, Φ₀ ∈ 𝒞^{−κ}_x come from the frozen gauge actions; A = g•A₀ (conn. action),
  Φ = g•Φ₀ = ρ(g)Φ₀ (Higgs action, L1071). ✓ (R-024 (2)).
- (A, Φ) ∈ ℐ_1 (`InitialClass` with T = 1), B an ℐ_1 flow for A, Ψ the propagation of Φ relative
  to B on (0, 1] with ρ_* (the V-action), i.e. (∂_s − Δ_{B(s)})Ψ = 0, Ψ(s) → Φ in 𝒞^{−κ}, in the
  R-021 (3) solution class. ✓ This is the source's Ψ with initial datum g•Φ₀.
- **κ conventions are consistent**: the gauge actions require `IsHolderGauge S (1 − κ) g`,
  i.e. 1/2 < 1 − κ < 1 ⇔ 0 < κ < 1/2; ℐ_1 and the propagation use the same κ. No spurious
  emptiness for κ ∈ (0, 1/2). For κ ∉ (0, 1/2) the witness set is empty and the norm is ⊤
  (consistent with R-024 (5), see F4).
- **Redundant B (F3).** `InitialClass S κ 1 A Φ` hides its own ∃ B′ with `IsInitialClassFlow S κ 1 A B′`
  and `covHolderNorm … 1 B′ Φ < ⊤`. The extra conjunct `IsInitialClassFlow S κ 1 A B` names the
  flow. Harmless: for 0 < κ < 1/2, `isInitialClassFlow_unique` gives B = B′ on (0, 1], and
  everything downstream (`IsCovHeatPropagation`, which reads B only at interior times through
  `covLap (B t)`; `covHolderNormOf`, reading B(s) for s ∈ (0, 1]; `gaugeInvNormOf`, reading
  s ∈ (0, 1]) depends on B only on (0, 1]. Hence the witness set is neither too small (any
  ℐ_1 flow can be named, B := B′ works) nor too large (every named B is an ℐ_1 flow). The
  finiteness `covHolderNorm … B′ Φ < ⊤` also yields a propagation, so Ψ exists without the
  propagator ∃! theorem. This is the literal shape fixed by R-024 (2).

### `gaugeInvNormOf` — FAIL (F1)
Weights: `ENNReal.ofReal (s ^ (κ / 2))`, `ENNReal.ofReal (s ^ ((1 : ℝ) / 2))` — real powers
(probe P3: `s ^ ((1:ℝ)/2) = Real.rpow s (1/2)` by `rfl`; it is **not** the ℕ-power `s ^ (1/2) = s^0`),
`ENNReal.ofReal s`. Norms: `twoFormNorm` for F_B and for each ∇_{B,i}F_B (R-024 (1)), `‖·‖ₑ` on V
(Euclidean from the inner product), L^∞ as ⨆ over 𝕋² (B, Ψ continuous at s > 0 on witnesses, so
sup = ess sup), outer ⨆ over s ∈ (0, 1]. The ingredients are right, **but the expression parses
wrongly** — see F1. The docstring states the intended formula; the body does not implement it.

### `gaugeInvNorm` — PASS (modulo F1)
`⨅ g A Φ B Ψ (_ : witness), gaugeInvNormOf S κ B Ψ`: infimum over all witnesses, ⊤ when none
(R-024 (2)); no choice, no junk branch. By the theorem, on 𝒞^{−κ} data with 0 < κ < 1/2 the
infimum is over a nonempty set of witnesses all giving one value, so it *is* that value.

## 3. The theorem `gaugeInvNorm_wellDefined`

### Five-bin table (every binder, expanded)

| # | Binder | Kind | Bin | Citation |
|---|---|---|---|---|
| 1 | `{n : ℕ}` | implicit | TYPING | Setting 1.1, G ≤ O(n) (R-012) |
| 2 | `{𝔤 : Type*}` | implicit | TYPING | Lie algebra carrier |
| 3 | `{V : Type*}` | implicit | TYPING | Higgs target, L1929 |
| 4–6 | `[NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [FiniteDimensional ℝ 𝔤]` | instance | TYPING | Setting 1.1 (ii) |
| 7–9 | `[NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]` | instance | TYPING | Setting 1.1 (iii) |
| 10 | `(S : YMHSetting n 𝔤 V)` | explicit | STANDING | Setting 1.1, frozen `ymhSetting_v1` (A-003) |
| 11 | `{κ : ℝ}` | implicit | TYPING | the regularity parameter of L1929 |
| 12 | `(hκ : 0 < κ)` | explicit | RULED | R-024 (5); standing κ small (L1048–1049), 𝒢_{1−κ} needs 1/2 < 1−κ (A-007); same premise as frozen `isInitialClassFlow_unique`, `existsUnique_isCovHeatPropagation` |
| 13 | `(hκ' : κ < 1 / 2)` | explicit | RULED | as 12 |
| 14 | `{A₀ : TestDual (OneFormVal 𝔤)}` | implicit | TYPING | L1929, L6623 |
| 15 | `{Φ₀ : TestDual V}` | implicit | TYPING | L1929, L6623 |
| 16 | `(hA₀ : A₀ ∈ negHolderSpace (-κ))` | explicit | SOURCE | "A₀, Φ₀ ∈ 𝒞^{−κ}_x" L6623 (L1929) |
| 17 | `(hΦ₀ : Φ₀ ∈ negHolderSpace (-κ))` | explicit | SOURCE | as 16 |

Counts: **SOURCE 2, STANDING 1, TYPING 12, RULED 2, EXCESS 0.**

All five non-typing premises are *necessary*: for κ ≤ 0 or κ ≥ 1/2, `IsHolderGauge S (1−κ)` is
unsatisfiable, so no witness exists and the existence clause would be false; without hA₀ / hΦ₀ the
gauge actions are unsatisfiable. No estimate, flow, gauge or bridge is assumed.

Conclusion shape: `(∃ g A Φ B Ψ, W) ∧ ∀ g A Φ B Ψ g' A' Φ' B' Ψ', W → W' → value = value'`, form (a)
of R-024 (3). Existence asserts an **ℐ_1** witness (lemma + remark, R-024 (4)). Elaborated type
recorded in §5.

### Truth: judged TRUE (for either parse of `gaugeInvNormOf`)

- **Existence.** `lemma:invnorm-well-def` (existence half, via `pr:admissible_timescale_general`)
  gives T > 0 and g ∈ 𝒢_{1−κ} with g•(A₀, Φ₀) ∈ ℐ_T; WLOG T ≤ 1 (ℐ_T ⊆ ℐ_{T'} for T' ≤ T by
  restriction); the remark (Råde global well-posedness; the flow extends smoothly to (0, 1], so
  the ℐ_1 weighted bounds hold — on [T, 1] the flow is smooth hence bounded; C⁰_t𝒞^{−κ}_x on [0, 1];
  linear covariant heat equation globally well posed, so ‖Φ‖_{𝒞^{−κ}_{A,1}} < ∞) gives ℐ_1. Lean
  witness: A := the unique g•A₀ (`existsUnique_isGaugeActionConn`), Φ := g•Φ₀
  (`existsUnique_isGaugeActionHiggs`), B := the ∃ B of `InitialClass S κ 1 A Φ`, Ψ := a
  propagation extracted from `covHolderNorm … 1 B Φ < ⊤` (an ⨅ over the empty set is ⊤). No
  propagator ∃! needed.
- **Value independence.** Two witnesses (g, A, Φ, B, Ψ), (g′, A′, Φ′, B′, Ψ′). With h := g g′⁻¹ the
  lemma gives h smooth and time independent, B = h•B′, Ψ = ρ(h)Ψ′. On all of (0, 1]: h•B′ is a YM
  flow (gauge covariance, h time independent) from h•A′ = (hg′)•A₀ = g•A₀ = A (composition of rough
  actions, by continuity of the extension), it satisfies the ℐ_1 bounds since |F_{h•B′}| = |F_{B′}|,
  |∇^*_{h•B′}F_{h•B′}| = |∇^*_{B′}F_{B′}|, so `isInitialClassFlow_unique` gives B = h•B′ on (0, 1];
  ρ(h)Ψ′ is a propagation of ρ(h)Φ′ = Φ relative to h•B′ = B in the R-021 class (ρ(h) orthogonal,
  smooth multiplication preserves C⁰_t𝒞^{−κ}), so uniqueness of the propagation gives Ψ = ρ(h)Ψ′.
  Pointwise invariance, per s and x: F_{h•B} = Ad_h F_B entrywise, so `twoFormNorm` is invariant
  (Ad_h an isometry of 𝔤 by `inner_Ad`); ∇_{h•B,i}F_{h•B} = Ad_h ∇_{B,i}F_B entrywise for each i
  (h smooth; `covDTwoForm` with ad), so each two-form norm, hence each sup_x, hence the Σ_i of sup_x,
  is invariant; ‖ρ(h)Ψ‖ = ‖Ψ‖ (ρ(h) a linear isometry). `gaugeInvNormOf` reads only s ∈ (0, 1].
  Hence equal values. Witnesses with the same g but different (A, Φ, B, Ψ) are the case h = 1
  (∃! of the gauge actions, ℐ_1 flow uniqueness, propagation uniqueness). Since every summand is
  separately invariant, this holds for the candidate's mis-parsed body too — the theorem cannot
  detect F1.
- **Finiteness on witnesses** (not claimed, but a sanity check): s^{(1+κ)/2}|F_B| bounded by
  `IsInitialClassFlow`; in 2D F_{jj} = 0 (bracket alternating, probe P7) and
  (∇^*F)_1 = ∇_2F_{12}, (∇^*F)_2 = −∇_1F_{12}, so s^{1+κ/2}|∇_{B,i}F_B| is bounded by the ∇^*F bound;
  s^{κ/2}|Ψ| bounded by `IsPropagationFrom`. So the value is finite on every witness.

## 4. Consumption by `thm:global_soft` (iii)

`gaugeInvNorm S κ (A t ω) (Φ t ω) : ℝ≥0∞`; (iii) reads naturally as
`⨆ t ≥ 0, ∫⁻ ω, gaugeInvNorm S κ (A t ω) (Φ t ω) ^ (p : ℝ) ∂P ≤ ENNReal.ofReal C` and the limsup
analogue: well typed, no coercions needed, ⊤ handled by the lintegral. Missing pieces are proof
obligations only (F5): ω-measurability of the integrand (lintegral is defined without it, but the
consumer proof will want it); "the norm equals gaugeInvNormOf at any witness" (an immediate
corollary of the theorem plus `iInf` over a nonempty set of one constant value — derive it as an
internal lemma once the theorem is sealed; it cannot be consumed while DRAFT, rule 4). The
frozen *statement* of `thm:global_soft` needs only the definition `gaugeInvNorm`, not the theorem.

## 5. Elaboration

From `mathlib_project/`: `nice -n 5 lake env lean <scratch>/GaugeInvNorm.lean` on a byte-identical
copy (sha256 re-verified `a97937c1…406b0d`): exactly one diagnostic,
`77:8: warning: declaration uses 'sorry'` (the theorem). `#print axioms gaugeInvNorm`:
`[propext, Classical.choice, Quot.sound]`; theorem additionally `sorryAx` (the registered draft hole).

`#check @gaugeInvNorm_wellDefined` : `∀ {n} {𝔤} {V} [6 instances] (S : YMHSetting n 𝔤 V) {κ : ℝ},
0 < κ → κ < 1 / 2 → ∀ {A₀ Φ₀}, A₀ ∈ negHolderSpace (-κ) → Φ₀ ∈ negHolderSpace (-κ) →
(∃ g A Φ B Ψ, IsGaugeInvNormWitness S κ A₀ Φ₀ g A Φ B Ψ) ∧ ∀ g A Φ B Ψ g' A' Φ' B' Ψ',
IsGaugeInvNormWitness … g A Φ B Ψ → IsGaugeInvNormWitness … g' A' Φ' B' Ψ' →
gaugeInvNormOf S κ B Ψ = gaugeInvNormOf S κ B' Ψ'`.

Allowlist: no `axiom`/`opaque`/`set_option`/metaprogramming/`native_decide`; imports are frozen
modules only (no DRAFT anchor imported, rule 4); `module`, `public import`, `@[expose] public
section` present (rule 5).

## Findings

- **F1 (BLOCKING — definition body does not match `main:eq-invnorm`; mechanical fix).** Mathlib's
  `⨆ x, body` parses its body at precedence 60, so it swallows a following `+`. The candidate body
  therefore elaborates (`#print`, and probe P2 by `rfl`) as
  `s^{κ/2} · ( s^{1/2} · ⨆ x, ( |F(x)| + s · Σ_i ⨆ x′, ( |∇_iF(x′)| + ⨆ x″, |Ψ(x″)| ) ) )`,
  i.e. s^{κ/2}( s^{1/2}‖F‖ + s^{3/2} Σ_i ‖∇_iF‖ + **2 s^{3/2}‖Ψ‖** ): wrong weight on ∇F, the Higgs
  term weighted by s^{(κ+3)/2} instead of s^{κ/2} and counted twice. The source reading fails `rfl`
  (P1). Concretely (P4, P5, real proofs): for B ≡ 0, Ψ ≡ c, κ ≥ 0 the source value is ‖c‖, whereas the
  candidate's value is ≥ 2‖c‖. The norms are not equivalent (the Ψ term loses s^{3/2} near s = 0),
  so this changes the consumer `thm:global_soft` (iii). **Fix** (verified: elaborates, equals the fully
  bracketed source formula by `rfl` (P1′), and gives ‖c‖ in P4):
  ```lean
    ⨆ s ∈ Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (κ / 2)) *
      (ENNReal.ofReal (s ^ ((1 : ℝ) / 2)) *
          (⨆ x : Torus2, ENNReal.ofReal (twoFormNorm (curvature S (B s) x))) +
        ENNReal.ofReal s * ∑ i : Fin 2, (⨆ x : Torus2,
          ENNReal.ofReal (twoFormNorm (covDTwoForm S.bracket (B s) i (curvature S (B s)) x))) +
        ⨆ x : Torus2, ‖Ψ s x‖ₑ)
  ```
  (The frozen `covHolderNormOf` is not affected: each of its ⨆ x is closed by a parenthesis.)
  Recommend that future audits of ENNReal formulas always include an `rfl` probe against the fully
  bracketed source reading.
- **F2 (Low, NOTE — docstring line citations; fix before freezing, docstrings are permanent).**
  `main:def-invnorm` is L1928–1933 (L1927 is blank); `lemma:invnorm-well-def` statement is
  L6622–6624 (L6625 is `\begin{proof}`). R-024's own text carries the same ranges; the orchestrator
  may correct the record. "L2603–2606 (two-form norm)" matches the frozen `TwoFormNorm` header's
  convention (the formula is at L2604–2607, inner product L2606), acceptable. L1931, L1662–1676,
  L2540–2545, L2606 are correct.
- **F3 (Low, NOTE).** The witness names B separately from the ∃ B′ inside `InitialClass`; harmless
  by `isInitialClassFlow_unique` and the (0, 1]-locality of every downstream reader (§2). This is
  R-024 (2)'s literal shape; no change requested.
- **F4 (Info).** For κ ∉ (0, 1/2) the witness set is empty (`IsHolderGauge` needs 1/2 < 1 − κ < 1),
  so the norm is ⊤ for every input; and for A₀ or Φ₀ ∉ 𝒞^{−κ} it is ⊤. Consistent with R-024 (5)
  ("defined for every κ"); worth stating in the walkthrough so the author knows "makes sense" means ⊤
  outside the range.
- **F5 (Low, NOTE, consumption).** For `thm:global_soft` (iii): ω-measurability of
  ω ↦ gaugeInvNorm S κ (A t ω) (Φ t ω), and the corollary "gaugeInvNorm = gaugeInvNormOf at any
  witness" are proof obligations (internal lemmas after sealing). Optionally, gauge invariance of
  `gaugeInvNorm` itself (‖g•(A₀,Φ₀)‖ = ‖(A₀,Φ₀)‖) may be wanted later; not a statement gap here.
- **F6 (Low, NOTE, style/freeze).** Names follow repository conventions (`covDTwoForm` ~
  `covDOneForm`, `gaugeInvNormOf`/`gaugeInvNorm` ~ `covHolderNormOf`/`covHolderNorm`,
  `IsGaugeInvNormWitness` UpperCamel for a Prop, `gaugeInvNorm_wellDefined`). At freeze: replace
  the "Draft … (UNAPPROVED)" header, split into five one-declaration modules with precise imports
  (`covDTwoForm` needs only `Frozen.Setting.CovD`; `gaugeInvNormOf` needs `Curvature`, `TwoFormNorm`,
  `covDTwoForm`; the theorem imports `gaugeInvNorm`'s module chain). R-024's GitHub trace is
  "pending" (R-017) — complete before freezing.

## Probes (scratch, deleted)

P1 the source (bracketed) reading `= gaugeInvNormOf` by `rfl`: **fails**; P2 the greedy reading
by `rfl`: succeeds; `#print gaugeInvNormOf` shows the nested ⨆ bodies. P3 `s ^ ((1:ℝ)/2) =
Real.rpow s (1/2)` by `rfl`. P1′ the parenthesized fix equals the fully bracketed source formula by
`rfl`. P4 fixed body: B ≡ 0, Ψ ≡ c, 0 ≤ κ ⇒ value = ‖c‖ₑ (via curvature of 0 = 0, ∇F = 0, sup at
s = 1). P5 candidate body, same data: value ≥ 2‖c‖ₑ. P6 fixed body ≥ ⨆ x ‖Ψ(1, x)‖ₑ (not trivially
0). P7 `S.bracket X X = 0` (so F_{jj} = 0). `#check`/`#print axioms` as in §5. All with real
proofs; the only `sorry` is the candidate's theorem body.
