# Independent pre-approval audit: Stream C, cutoff functions, renormalisation constants, parameter abbreviations (`Renorm.lean.txt`)

Recorded by the Stream C orchestrator from the auditor's returned report (text unchanged below
this note). Date: 2026-11-17. Auditor: independent Claude Opus 5.5 sub-agent, not the candidate
author. Read-only: nothing in the repository was edited or staged (`git status` clean). Scratch
directory from `mktemp -d`; all probe files deleted and the directory removed. Lean run only as
`nice -n 5 lake env lean <scratch file>`, one process at a time.

Candidate: `formalization/candidates/Renorm.lean.txt` (UNAPPROVED), draft 1.
SHA256 `c0d8211022a921c678aa5fd6a712e518f3747ba9efe3d7025edd60af976868ef`: recomputed, matches (137 lines).
Source: `Yang-Mills_Global.tex` SHA256 `ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c`:
recomputed, matches the pin.
Rulings read: R-008, R-010, R-017, R-019, R-022, R-024, A-003 (frozen `YMHSetting`), R-027 (Q1–Q10;
`formalization/source-notes/stream-c.md` §3 and the GitHub trace, issue comment 6966453864 by
`bbringmann`, read with `gh api`; the trace agrees with the notes).

**Verdict: PASS WITH NOTES. No BLOCKING finding.** Every formula matches the fully bracketed source
formula by `rfl` (or `simp` pointwise for the operator compositions); 𝐁 satisfies the source's
defining relation and is the unique such linear map (proved); `casimir_basis_indep` is TRUE and was
proved sorry-free in a probe; `mollifierClass_nonempty` is TRUE (witness derivatives ≤ ≈2.7·10⁴¹
for k ≤ 20 vs 1000! ≈ 10^2567.6); junk values are harmless and C_ρ is provably ε-independent for
ε ≠ 0. EXCESS 0 for both theorems. NON-BLOCKING: F1 (freeze 𝐁's characterization), F2
(`casimir_basis_indep` can be PROVED now rather than left DRAFT).

```text
DECLARATION_FIDELITY: PASS (all 14 declarations)
DRAFT_ALLOWLIST: PASS (exactly two `sorry`, the bodies of the two intended DRAFT_SORRY theorems)
PROOF_STATUS: FROZEN_UNPROVED for both theorems once frozen (casimir_basis_indep can be PROVED immediately, F2)
```

| Declaration | Verdict |
|---|---|
| `mollifierClass` | PASS (faithful to `main:eq-mcP` under R-027 Q1/Q2) |
| `mollifierClass_nonempty` | PASS; EXCESS 0; judged TRUE (F3: Lean proof needs explicit derivative bounds) |
| `rhoEps` | PASS |
| `bil` | PASS WITH NOTES (F1, F8) |
| `casimirGG` | PASS |
| `casimirGV` | PASS |
| `casimirVG` | PASS |
| `casimir_basis_indep` | PASS; EXCESS 0; TRUE, proved in probe (F2) |
| `sigmaSq` | PASS |
| `cRho` | PASS (Q5 reading confirmed by extra source evidence, F7) |
| `renormA` | PASS (extra ε argument harmless: ε-independence proved, F5) |
| `renormPhi` | PASS |
| `kappaOf` | PASS |
| `rOf` | PASS |

## 1. Source reconstruction (independent)

- **𝒫 (L1679–1685).** "C_𝒫 a sufficiently large constant (say C_𝒫 = 1000!), which will be fixed
  throughout the rest of the article." 𝒫 := {ρ ∈ C^∞([0,∞) → [0,1]) | ρ|_{[0,1]} = 0,
  ρ′|_{[1,2]} ≥ 0, ρ|_{[2,∞)} = 1, ‖ρ^{(k)}‖_{L^∞} ≤ C_𝒫 for 0 ≤ k ≤ 20}. C_𝒫 appears only at
  L1679 and L1683.
- **ρ_ε (L1686–1688).** For ρ ∈ 𝒫, ε ∈ 2^{−ℕ₀} (`\sdyadic`, L269): ρ_ε(t) := ρ(ε^{−2}t). L1690:
  "its derivative ρ′_ε is an L¹-normalised smooth cutoff … converges to the Dirac delta."
- **𝐁 (L1108–1110).** "𝐁 : V ⊗ V → 𝔤 is the linear map uniquely determined by
  ⟨𝐁(u⊗v), h⟩_𝔤 = ⟨u, ρ_*(h)v⟩_V." Skew-symmetric (L1111).
- **Casimir maps (`prelim:def-Casimir-induced`, L3303–3318).** (u_a), (v_m) orthonormal bases of 𝔤
  and V; summation convention; macros `\ONBg` = u, `\ONBV` = v (L687–688).
  Cov^𝔤_𝔤(A) = [u^a,[u_a,A]] (L3310); Cov^𝔤_V(A) = 𝐁(v_m ⊗ ρ_*(A)v^m) (L3312);
  Cov^V_𝔤(Φ) = ρ_*(u_a)ρ_*(u^a)Φ (L3314); Cov^V_V(Φ) = ⟨v_m,Φ⟩v^m = Φ (L3316). Subscript = basis
  space, superscript = space acted on (L3320). G-covariance of all four: `prelim:lem-G-covariance`
  (L3324–3326). Cov^V_V is used nowhere else; the source writes Id_V explicitly in C^Φ.
- **Renormalisation constants (`main:def-renormalization-constant`, L1758–1770).** For ρ ∈ 𝒫,
  ε ∈ 2^{−ℕ₀}: σ²_{ρ,ε} = ∫_0^1 ρ_ε²(t)/(8πt) dt; C_ρ = ∫_0^∞ (∫_0^t ρ_ε(s)ds) ρ′_ε(t)/(8πt) dt;
  C^A_ρ = C_ρ(Cov^𝔤_𝔤 + Cov^𝔤_V) − (1/8π)Cov^𝔤_V; C^Φ_{ρ,ε} = (−σ² + C_ρ)Cov^V_𝔤 + (dim V + 2)σ² Id_V − 𝖬.
  Restated identically at `local:eq-renormalization-operators` (L7687–7692). Remark L1775–1776:
  "C_ρ does not depend on ε … the two instances of ρ_ε … can be replaced by ρ." In SYMH-ε
  (L1712–1717) the constants enter as +C^A_ρ(A_ε − B) and +C^Φ_{ρ,ε}(Φ_ε), "we have absorbed the mass
  term" (L1715); the coordinate form (L7698) applies C^A_ρ componentwise, C^A_ρ(A_ε − B)^k.
- **Parameters (L2491–2526).** κ := ϰ⁶⁴ (L2508), r := ϰ^{−128} (L2509), ϰ > 0 small.

## 2. Fidelity of the definitions

### `mollifierClass` (PASS)

Body: `ContDiff ℝ (⊤ : ℕ∞) ρ`, values in [0,1] on Ici 0, ρ = 0 on Icc 0 1, `0 ≤ deriv ρ` on
Icc 1 2, ρ = 1 on Ici 2, `∀ k ≤ 20, ∀ t ≥ 0, |iteratedDeriv k ρ t| ≤ (1000! : ℝ)`.

- Smoothness exponent (P5): `ContDiff ℝ (⊤ : ℕ∞) ρ ↔ ContDiff ℝ ∞ ρ` by `Iff.rfl`, and
  `((⊤ : ℕ∞) : WithTop ℕ∞) ≠ ω`: C^∞, not analytic (an analytic class would be empty).
- Equivalence with the source (R-027 Q1): a source ρ extends by 0 on (−∞,0) to a C^∞ function on ℝ
  (it vanishes on [0,1]); a Lean ρ restricts. Two-sided `deriv`/`iteratedDeriv` at t ≥ 0 agree with
  the one-sided ones since ρ is C^∞ on ℝ; at t = 0 all derivatives are 0 (ρ ≡ 0 on [0,1]); at 1, 2
  the two-sided derivative is the source's ρ′.
- Sup bound: pointwise sup over t ≥ 0; ρ^{(k)} continuous, so sup = ess sup.
- k = 0 is implied by the range condition (1 ≤ 1000!, P8).
- Nothing weaker or stronger than the source under R-027 Q1/Q2; the only extra freedom is the value
  of ρ on (−∞,0), unconstrained (F4). C_𝒫 the literal `Nat.factorial 1000` (R-027 Q2).

```text
BODY_MATCH: OK
PUBLIC_CARRIER: OK (Set (ℝ → ℝ); R-027 Q1)
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A (no choice)
DEFINITION_VERDICT: PASS
```

### `rhoEps` (PASS)

`rhoEps ρ ε t = ρ ((ε ^ (-2 : ℤ)) * t)` by `rfl` (P2). Concrete: `rhoEps ρ (1/2) t = ρ (4 * t)`;
`rhoEps ρ (2 ^ (-(k:ℤ))) t = ρ (4 ^ k * t)`; `rhoEps ρ 0 t = ρ 0` (junk, F5). Defined for every
real ε (R-027 Q3).

```text
BODY_MATCH: OK
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### `bil` (PASS WITH NOTES)

- Construction: trilinear form (u, v, h) ↦ ⟪u, ρ_*(h)v⟫ via `LinearMap.mk₂`, lifted by
  `TensorProduct.lift`, composed with `LinearMap.toContinuousLinearMap` and `(toDual ℝ 𝔤).symm`
  (R-027 Q6).
- Defining relation (P3): `inner ℝ (bil S (u ⊗ₜ v)) h = inner ℝ u (S.ρStar h v)` by `simp [bil]`;
  argument order matches the source.
- Uniqueness (P3): any `L : V ⊗[ℝ] V →ₗ[ℝ] 𝔤` with this relation equals `bil S`
  (`TensorProduct.ext'`, `ext_inner_right`).
- Tensor order: 𝐁 is skew, so order matters for the sign; the candidate uses 𝐁(u ⊗ v) ↔
  ⟨u, ρ_*(h)v⟩ exactly as L1110.
- The four proof terms are acceptable in a frozen definition: Props (proof irrelevance), nothing
  forbidden, kernel-replayed. Caveat F8: they depend on the simp set of the module's imports. A
  tactic-free equivalent was checked to agree (P11).
- `CompleteSpace 𝔤` for `toDual` from `FiniteDimensional`.

```text
BODY_MATCH: OK
PUBLIC_CARRIER: OK (V ⊗[ℝ] V →ₗ[ℝ] 𝔤, R-027 Q6)
WELL_DEFINEDNESS: OK (explicit construction)
CHARACTERIZATION: PROVED_IN_AUDIT_PROBE (relation + uniqueness, P3); recommend freezing it, F1
CHOICE_INDEPENDENCE: N/A (no choice; Riesz is canonical)
DEFINITION_VERDICT: PASS
```

### Casimir maps (PASS, all three)

Pointwise by `simp` (P2):
- `casimirGG S u A = ∑ a, S.bracket (u a) (S.bracket (u a) A)` = [u^a,[u_a,A]] (u^a = u_a for an
  orthonormal basis; `bracket X Y = [X,Y]` by `ι_bracket`);
- `casimirGV S v A = ∑ m, bil S (v m ⊗ₜ S.ρStar A (v m))` = 𝐁(v_m ⊗ ρ_*(A)v^m), same tensor order;
- `casimirVG S u Φ = ∑ a, S.ρStar (u a) (S.ρStar (u a) Φ)` = ρ_*(u_a)ρ_*(u^a)Φ.

`casimirGV` takes a basis of V and acts on 𝔤; the others a basis of 𝔤 (L3320 convention). Types
`𝔤 →ₗ[ℝ] 𝔤`, `𝔤 →ₗ[ℝ] 𝔤`, `V →ₗ[ℝ] V` fit SYMH-ε (componentwise C^A_ρ, L7698; C^Φ on Φ_ε).
Omitting Cov^V_V is fine (= Id_V, unused; Id_V explicit in C^Φ).

```text
BODY_MATCH: OK (×3)
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: OK (basis an explicit argument, R-027 Q4 (a))
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: covered by casimir_basis_indep (TRUE, proved in probe, F2)
DEFINITION_VERDICT: PASS
```

### `sigmaSq`, `cRho` (PASS)

- Bracket checks (P2, `rfl`): `sigmaSq ρ ε = ∫ t in 0..1, ((rhoEps ρ ε t)^2 / (8*π*t))`;
  `cRho ρ ε = ∫ t in Ioi 0, (((∫ s in 0..t, rhoEps ρ ε s) * deriv (rhoEps ρ ε) t) / (8*π*t))`;
  `simp only [mul_div_assoc]` gives the source grouping (∫ρ_ε)·(ρ′_ε(t)/(8πt)). ∫_0^∞ as `Ioi 0`
  (same for Lebesgue measure).
- Integrability for ρ ∈ 𝒫, ε ∈ 2^{−ℕ₀}: σ² (P13) — `IntervalIntegrable (fun t => rhoEps ρ ε t ^ 2 /
  (8*π*t)) volume 0 1` for every ρ ∈ 𝒫 and every ε ≠ 0 (integrand vanishes for t ≤ ε², bounded by
  ε^{−2}/(8π)). C_ρ — P6: `deriv (rhoEps ρ ε) t = ε^(-2) * deriv ρ (ε^(-2)*t)` (no differentiability
  hypothesis); ρ′ = 0 on [0,1] ∪ [2,∞); integrand vanishes outside [ε², 2ε²] and is continuous on that
  compact subset of (0,∞): integrable, and the Lebesgue integral over Ioi 0 equals the source's
  improper integral. No division by zero (0 ∉ Ioi 0).
- ρ′_ε = (ρ_ε)′ (R-027 Q5) confirmed (F7). P14: `cRho ρ ε = cRho ρ 1` for every ε ≠ 0 and every
  ρ : ℝ → ℝ (remark L1775–1776); under (ρ′)_ε the constant would be ε² · (value at ε = 1),
  contradicting the remark.
- Junk at ε = 0 (P4): σ²_{ρ,0} = 0, cRho ρ 0 = 0 for ρ ∈ 𝒫. Also σ²_{ρ,1} = 0 for ρ ∈ 𝒫 (correct
  source value).

```text
BODY_MATCH: OK
PUBLIC_CARRIER: OK (ℝ)
WELL_DEFINEDNESS: OK (integrable on 𝒫 × 2^{−ℕ₀}; junk only at ε = 0)
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

### `renormA`, `renormPhi` (PASS)

- Bracket checks (P2, `rfl`): `renormA = (cRho ρ ε • (GG + GV)) − ((1/(8π)) • GV)`;
  `renormPhi = (((−σ² + C) • VG) + (((finrank V : ℝ) + 2) * σ²) • id) − S.mass.toLinearMap`.
- Pointwise (simp): `renormA … A = C • (GG A + GV A) − (1/(8π)) • GV A`;
  `renormPhi … Φ = (−σ²+C) • VG Φ + ((dim V+2)σ²) • Φ − S.mass Φ`.
- Signs match L1766–1767; 1/(8π) is `1 / (8 * Real.pi)`; dim V is `Module.finrank ℝ V` cast to ℝ;
  −𝖬 is the frozen `S.mass`, matching L1715 (sign agrees with L1104 and the +C^Φ term of SYMH-ε);
  `stdOrthonormalBasis` per R-027 Q4.
- Extra ε of `renormA` (R-027 Q5): since cRho is ε-independent for ε ≠ 0 (P14),
  `renormA S ρ (2^{-k})` is the source's ε-free C^A_ρ for every k.

```text
BODY_MATCH: OK
PUBLIC_CARRIER: OK (𝔤 →ₗ[ℝ] 𝔤, V →ₗ[ℝ] V)
WELL_DEFINEDNESS: OK
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: stdOrthonormalBasis is a choice; value choice-free by casimir_basis_indep (TRUE, F2)
DEFINITION_VERDICT: PASS
```

### `kappaOf`, `rOf` (PASS)

`kappaOf ϰ = ϰ ^ (64 : ℕ)` (P4: = `ϰ ^ (64 : ℤ)`, `kappaOf 2 = 18446744073709551616`);
`rOf ϰ = ϰ ^ (-128 : ℤ)` (P4: `rOf 2 = 1/2^128`); `rOf 0 = 0` junk, harmless (ϰ > 0 in the R-027 Q9
prefix). Matches L2508–2509 and R-027 Q10.

```text
BODY_MATCH: OK
PUBLIC_CARRIER: OK
WELL_DEFINEDNESS: N/A_LITERAL
CHARACTERIZATION: N/A_LITERAL
CHOICE_INDEPENDENCE: N/A
DEFINITION_VERDICT: PASS
```

## 3. Theorems: five-bin tables

### `mollifierClass_nonempty : mollifierClass.Nonempty`

No binders. Counts: SOURCE 0, STANDING 0, TYPING 0, RULED 0, EXCESS 0. Ruled by R-027 Q2 (R-008's
"for every ρ ∈ 𝒫" not vacuous).

Truth: TRUE. Witness t ↦ `Real.smoothTransition (t − 1)`. P7 proves the five qualitative conjuncts
in Lean. Derivative bound by exact Taylor-mode series arithmetic (Python `decimal`, 80 digits, 4000
grid points in (0,1)):

| k | max \|f^{(k)}\| |
|---|---|
| 1 | 2 (exact, at 1/2) |
| 5 | 7.7·10⁴ |
| 10 | 1.2·10¹⁵ |
| 15 | 3.3·10²⁷ |
| 20 | 2.7·10⁴¹ |

against log₁₀(1000!) = 2567.6. The Lean proof is quantitative (F3).

### `casimir_basis_indep`

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1–3 | `{n} {𝔤 V}` | TYPING | Setting 1.1 (A-003) |
| 4–9 | the six instances on 𝔤, V | TYPING | Setting 1.1 (ii), (iii) |
| 10 | `(S : YMHSetting n 𝔤 V)` | STANDING | frozen `ymhSetting_v1` (A-003) |
| 11–14 | `{ι₁ ι₂ μ₁ μ₂ : Type*}` (four independent universes, `pp.universes`) | TYPING | index types of the bases |
| 15–18 | the four `[Fintype _]` | TYPING | required by `OrthonormalBasis` |
| 19 | `(u₁ : OrthonormalBasis ι₁ ℝ 𝔤)` | SOURCE | "let (u_a) be an orthonormal basis", L3305 |
| 20 | `(v₁ : OrthonormalBasis μ₁ ℝ V)` | SOURCE | L3305 |
| 21 | `(u₂ : OrthonormalBasis ι₂ ℝ 𝔤)` | RULED | R-027 Q4 (a), basis independence |
| 22 | `(v₂ : OrthonormalBasis μ₂ ℝ V)` | RULED | R-027 Q4 (a) |

Counts: SOURCE 2, STANDING 1, TYPING 15, RULED 2, **EXCESS 0**.

Truth: TRUE, proved in probe P9/P10, sorry-free. General lemma: for any bilinear f : E →ₗ E →ₗ F
and two orthonormal bases, Σᵢ f(b₁ i)(b₁ i) = Σⱼ f(b₂ j)(b₂ j) (`sum_repr'` twice), instantiated
with the composition of brackets (GG), of ρ_* maps (VG), and f(x,y) = 𝐁(x ⊗ ρ_*(A)y) (GV).
`#print axioms`: `[propext, Classical.choice, Quot.sound]`.

## 4. Excess and omissions

No declaration adds or omits a condition relative to the source or R-027. Proof-side objects the
statements do not need: Cov^V_V (= Id_V); C_𝒫 as a separate name (inline literal);
`prelim:lem-G-covariance` (statements use only the specific constants; SYMH-ε's arbitrary
G-covariant constants (L1706) are Stream E's concern). The dyadic set 2^{−ℕ₀} is left to the
statements (R-027 Q3). ρ′_ε needs no separate definition: `deriv (rhoEps ρ ε)`; Stream E uses it at
nonnegative arguments t − s, s ∈ [0,t] (L1696–1697, L7673–7677). Nothing in scope that the main
theorems need is missing.

## 5. Elaboration and form

`nice -n 5 lake env lean <scratch>/Renorm.lean` on a byte-identical copy (sha256 re-verified):
exactly two diagnostics, `45:8` and `91:8: warning: declaration uses 'sorry'`. `#print axioms`:
`mollifierClass`, `renormA`, `renormPhi`: `[propext, Classical.choice, Quot.sound]`; both theorems
additionally `sorryAx`. Forbidden-construct grep: only the two `sorry` lines. HARD RULE 5: `module`
first, all imports `public import` one per line, `@[expose] public section`, 137 lines. Imports: the
frozen `YMHSetting` plus Mathlib; no DRAFT anchor imported (HARD RULE 4). `#check`: `mollifierClass`,
`rhoEps`, `sigmaSq`, `cRho`, `kappaOf`, `rOf` carry no 𝔤/V instance arguments.

## Findings

**F1 (NON-BLOCKING): freeze the characterization of 𝐁.** The source defines 𝐁 by the relation at
L1110 ("uniquely determined"); the candidate gives a construction and states the relation only in
the docstring. Stream E and the Casimir proofs will need it. Recommend landing these with `bil` as
SEALED proved theorems (e.g. a module `BilChar`); both checked in P3:

```lean
theorem inner_bil (S : YMHSetting n 𝔤 V) (u v : V) (h : 𝔤) :
    inner ℝ (bil S (u ⊗ₜ[ℝ] v)) h = inner ℝ u (S.ρStar h v) := by
  simp [bil]

theorem bil_unique (S : YMHSetting n 𝔤 V) (L : V ⊗[ℝ] V →ₗ[ℝ] 𝔤)
    (hL : ∀ (u v : V) (h : 𝔤), inner ℝ (L (u ⊗ₜ[ℝ] v)) h = inner ℝ u (S.ρStar h v)) :
    L = bil S := by
  apply TensorProduct.ext'
  intro u v
  apply ext_inner_right ℝ
  intro h
  rw [hL, inner_bil]
```

**F2 (NON-BLOCKING): `casimir_basis_indep` is provable now** and can go straight to PROVED (sealed,
with the independent audit) instead of sitting as DRAFT_SORRY, making the choice-independence of
`renormA`/`renormPhi` usable in production immediately. Proof checked in P9/P10 with only the
candidate's imports:

```lean
theorem sum_bilin_onb_eq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] E →ₗ[ℝ] F)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (b₁ : OrthonormalBasis ι₁ ℝ E)
    (b₂ : OrthonormalBasis ι₂ ℝ E) : ∑ i, f (b₁ i) (b₁ i) = ∑ j, f (b₂ j) (b₂ j) := by
  have h1 : ∀ j, f (b₂ j) = ∑ i, inner ℝ (b₁ i) (b₂ j) • f (b₁ i) := by
    intro j
    conv_lhs => rw [← b₁.sum_repr' (b₂ j)]
    simp [map_sum]
  calc ∑ i, f (b₁ i) (b₁ i)
      = ∑ i, f (b₁ i) (∑ j, inner ℝ (b₂ j) (b₁ i) • b₂ j) := by simp only [b₂.sum_repr']
    _ = ∑ j, ∑ i, inner ℝ (b₁ i) (b₂ j) • f (b₁ i) (b₂ j) := by
        simp only [map_sum, map_smul, real_inner_comm]
        exact Finset.sum_comm
    _ = ∑ j, f (b₂ j) (b₂ j) := by
        simp only [h1, LinearMap.sum_apply, LinearMap.smul_apply]
-- GG: sum_bilin_onb_eq ((LinearMap.mul ℝ (𝔤 →ₗ[ℝ] 𝔤) ∘ₗ S.bracket).compl₂ S.bracket) u₁ u₂
-- VG: sum_bilin_onb_eq ((LinearMap.mul ℝ (V →ₗ[ℝ] V) ∘ₗ ContinuousLinearMap.coeLM ℝ ∘ₗ S.ρStar).compl₂
--       (ContinuousLinearMap.coeLM ℝ ∘ₗ S.ρStar)) u₁ u₂
-- GV: by ext A; simp only [casimirGV, LinearMap.sum_apply, LinearMap.comp_apply];
--       exact sum_bilin_onb_eq (((TensorProduct.mk ℝ V V).compr₂ (bil S)).compl₂ (S.ρStar A).toLinearMap) v₁ v₂
```

**F3 (NOTE): `mollifierClass_nonempty` is true, but its Lean proof is quantitative.** Mathlib has no
explicit bounds on the derivatives of `Real.smoothTransition`, and the transition width is fixed at
1, so no rescaling avoids the bound. A crude explicit bound (e.g. |f^{(k)}| ≤ 10^{100} for k ≤ 20)
plus 10^{100} ≤ 1000! (`Nat.factorial_le`, `Nat.factorial_mul_pow_le_factorial`) suffices; the true
maxima are ≤ 2.7·10⁴¹. The proof-only import `Mathlib.Analysis.SpecialFunctions.SmoothTransition`
belongs in the provider, not the anchor (R-019 guard rule 2).

**F4 (NOTE): ρ on (−∞,0) is unconstrained (R-027 Q1).** Harmless for every use in scope (σ², C_ρ and
the noise kernels ρ′_ε(t − s), s ∈ [0,t], evaluate ρ_ε only at t ≥ 0; derivatives at 0 are the
one-sided ones, = 0). Stream E must not evaluate ρ′_ε at negative arguments (e.g. a convolution over
all of ℝ) without restricting.

**F5 (NOTE): junk values are harmless.** ε = 0: ρ_0 ≡ ρ(0) = 0, so σ² = C_ρ = 0 (P4); negative ε
behaves as |ε|; `cRho ρ ε = cRho ρ 1` for all ε ≠ 0 and all ρ (P14), so the ε of `renormA` reproduces
the source's ε-free C^A_ρ. Statement drafters must take the limit along ε = 2^{−k} (R-027 Q3), never
through ε = 0.

**F6 (NOTE): coordinate types with Stream E.** C^A_ρ, C^Φ_{ρ,ε} are `→ₗ`, not `→L` (fine in finite
dimension, `LinearMap.toContinuousLinearMap`). SYMH-ε applies C^A_ρ componentwise to A_ε − B
(L7698); its constants slot takes arbitrary G-covariant endomorphisms (L1706). Stream E's slot type
should match `𝔤 →ₗ[ℝ] 𝔤`, `V →ₗ[ℝ] V`.

**F7 (NOTE): extra source evidence for R-027 Q5** not cited in the source notes: L7677 ("ρ′_ε is its
time-derivative"), L11882 (ρ′_ε(s) ≲ ε^{−2}), L17545 ((1/4π²)·π/(2t) = 1/(8πt), reproducing C_ρ).
R-027 is consistent with the source on every point checked.

**F8 (NOTE): the tactic proofs inside `bil`.** Acceptable (proof-irrelevant, nothing forbidden,
kernel-replayed), but slightly brittle under the per-declaration split because `simp` depends on the
split module's imports: keep the candidate's import list on `bil`'s module. Optional tactic-free
equivalent (checked equal on pure tensors, P11), replacing the `LinearMap.mk₂ …` argument of
`TensorProduct.lift`:

```lean
((LinearMap.llcomp ℝ 𝔤 V ℝ).comp (innerₗ V)).compl₂ ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar).flip
```

**F9 (NOTE): freeze recipe.** `Mathlib.Analysis.InnerProductSpace.Dual`, `…PiL2`,
`Mathlib.LinearAlgebra.TensorProduct.Basic`, `…IteratedDeriv.Defs`, `Mathlib.Data.Nat.Factorial.Basic`
are not yet imported directly by any project module; fine under R-019 guard rule 2 once the SEALED
definition modules (which import them) are in the root closure. The two DRAFT theorem modules then
need only project imports (the definition modules).

## Probes (scratch only, all deleted)

- P1: `#check` of every declaration; `pp.universes` on `casimir_basis_indep`; `#print axioms`.
- P2: `rfl` bracket checks (`rhoEps`, `sigmaSq`, `cRho`, `renormA`, `renormPhi`); `simp` pointwise
  forms of the three Casimir maps and both operators; source grouping of C_ρ via `mul_div_assoc`.
- P3: `inner_bil` and `bil_unique`, proved.
- P4: concrete values (`kappaOf 2`, `rOf 2`, `rOf 0`, `kappaOf x = x ^ (64:ℤ)`, `rhoEps ρ (1/2)`,
  dyadic `rhoEps`, `rhoEps ρ 0`); σ²_{ρ,1} = 0; σ²_{ρ,0} = C_{ρ,0} = 0 on 𝒫.
- P5: `ContDiff ℝ (⊤ : ℕ∞)` is C^∞ (`Iff.rfl`), `(⊤ : ℕ∞) ≠ ω`.
- P6: chain rule for `deriv (rhoEps ρ ε)` without differentiability hypothesis.
- P7: `smoothTransition (· − 1)` satisfies the five qualitative conditions of 𝒫.
- P8: 1 ≤ 1000!.
- P9/P10: basis independence of all three Casimir maps; the exact frozen statement proved.
- P11: tactic-free 𝐁 agrees with `bil`.
- P13: σ² integrand interval-integrable for ρ ∈ 𝒫, ε ≠ 0.
- P14: `cRho ρ ε = cRho ρ 1` for ε ≠ 0 (remark L1775); under (ρ′)_ε the constant scales by ε².
- Numerical (Python `decimal`, Taylor-mode series): max |smoothTransition^{(k)}| for k ≤ 20.

## Final verdict

**PASS WITH NOTES.** All 14 declarations match the source read through R-027 Q1–Q10: formulas
verified by `rfl` against fully bracketed source expressions; 𝐁 satisfies its defining relation and
is unique; the Casimir maps use the right bases, spaces and tensor order; signs, 1/(8π), dim V + 2
and −𝖬 are correct; κ, r literal. Both theorems have EXCESS 0 and are true (`casimir_basis_indep`
proved outright in probes; `mollifierClass_nonempty` numerically verified with a margin of about
10^2526). Junk values (ε = 0, ρ on (−∞,0), `rOf 0`) never reach the source-relevant domain, and the ε
of `renormA` is provably irrelevant for ε ≠ 0.

Findings and fixes: F1 (NON-BLOCKING) freeze `inner_bil`, `bil_unique` as proved theorems next to
`bil`; F2 (NON-BLOCKING) prove `casimir_basis_indep` now with `sum_bilin_onb_eq`; F3–F9 NOTES as
above.
