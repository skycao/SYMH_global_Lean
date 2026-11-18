# Constants and parameters: source notes (Stream C, #18)

Status: research notes, 2026-11-17, Stream C orchestrator session (Bjoern Bringmann, R-025).
Evidence only: nothing here is approved or frozen. Source passages read by the orchestrator
against the pinned source (sha256 `ab21a814…e96b7c`); Lean sketches in §4 elaborated in a
scratch probe against the frozen library at `main` = `9b22e59` (probe deleted). Design items
refer to `formalization/PHASE2-DESIGN.md`: 11 (𝒫, ρ_ε), 12 (renormalisation constants, Casimir
operators), 17 (parameter hierarchy).

Proposed split into two layers:

- **C1** (items 11 partly, 12): 𝒫, ρ_ε, the map 𝐁, the Casimir maps, σ²_{ρ,ε}, C_ρ, C^A_ρ, C^Φ_{ρ,ε}.
  Mostly literal; needed by Stream E (SYMH-ε, noise approximations) and by item (i) of both
  theorems.
- **C2** (item 17): the parameter hierarchy. Mostly a reading question (the quantifier prefix of
  both theorems); needed by Stream B and by the final theorem statements.

## Key findings

1. **ρ′_ε means (ρ_ε)′** (the derivative of ρ_ε, not (ρ′)_ε). L1690: "its derivative ρ′_ε is an
   L¹-normalised smooth cutoff function", and ∫(ρ_ε)′ = 1 while ∫(ρ′)_ε = ε². This reading also
   makes C_ρ independent of ε (substitute t = ε²u: C_ρ = ∫_0^∞ (∫_0^u ρ) ρ′(u)/(8πu) du), which
   matches the notation 𝖢_ρ, 𝖢^A_ρ without ε (macros L220, L590). Stream E uses the same ρ′_ε
   (L1697–1698).
2. **The map 𝐁 : V ⊗ V → 𝔤 is not frozen yet** (L1108–1110: ⟨𝐁(u ⊗ v), h⟩_𝔤 = ⟨u, ρ_*(h)v⟩_V).
   It is needed both by the Casimir map Cov^𝔤_V (Stream C) and by SYMH-ε (Stream E). Proposal:
   Stream C freezes it, as a bilinear map V → V → 𝔤 via `InnerProductSpace.toDual` (elaborates,
   §4).
3. **All four Casimir maps are basis-independent,** but the source defines them through
   orthonormal bases (L3303–3312). In particular ⟨Cov^𝔤_V(A), h⟩ = tr(ρ_*(h) ρ_*(A)), and
   Cov^V_V = Id (the source says so). Lean needs either a chosen basis or a basis-free form (Q4).
4. **𝒫 must be nonempty** for item (i) ("for every ρ ∈ 𝒫", R-008) not to be vacuous. Natural
   witness: t ↦ `Real.smoothTransition (t - 1)` (Mathlib), which is 0 on (−∞, 1], 1 on [2, ∞),
   monotone and smooth; whether its first 20 derivatives are ≤ C_𝒫 = 1000! is a quantitative
   check (certainly true, but not a one-liner in Lean). Audit item; possibly a frozen
   nonemptiness theorem (Q2).
5. **Most parameters drop out of the theorem statements.** The statements (with 𝖤, T^{(1)},
   T^{(2)} and the global norms unfolded) mention only κ, r, γ₀, γ₁, γ₂ = 3, ε₀ and δ_step. The
   other parameters of L2491–2526 (λ, λ₁, λ₂ = ϰ, θ, θ′, δ₁ = δ₂, δ_loss, 𝔞, T₀) are proof-side;
   in a "for all sufficiently small, nested" prefix their quantifiers can be removed without
   changing the meaning (∀ᶠ x, Q ↔ Q when Q does not mention x). T₀ enters only through
   δ_step ≤ T₀ (L1987), which a "δ_step sufficiently small" quantifier already absorbs.
6. **The textual order and the ≪-order of L2524 differ** (Q7). L2522 says 𝔞, γ₀, γ₁, ε₀ are
   defined after ϰ, but λ₂ ≪ 𝔞 ≪ γ₁ − 4 ≪ γ₀ − 2 ≪ 1 (with λ₂ = ϰ) means γ₀ − 2 is chosen first,
   then γ₁ − 4, then 𝔞, then ϰ. R-010 says "nested in the source's order"; which order is meant
   matters for the quantifier prefix.
7. **ε₀ is "there exists", not "for all small"** in `pr:admissible_timescale` (L13392–13394:
   "There exists a choice of ε₀ independent of δ_step … such that"), and
   `remark:logtimestep-stepupperbound` (L13446–13448) "fixes" it; δ_step "can always be chosen as
   small as we want" (L13447). L2524 has ε₀ ≪ δ_loss. Since ε₀ enters item (v) of
   `thm:global_hard` (through T^{(1)} in the horizon of the global norms), the quantifier on ε₀
   is part of the statement (Q8).

## 1. Transcription

**𝒫 and ρ_ε** (L1679–1690). C_𝒫 is "a sufficiently large constant (say C_𝒫 = 1000!), which will
be fixed throughout the rest of the article".
𝒫 := {ρ ∈ C^∞([0, ∞) → [0, 1]) | ρ|_{[0,1]} = 0, ρ′|_{[1,2]} ≥ 0, ρ|_{[2,∞)} = 1, and
‖ρ^{(k)}‖_{L^∞} ≤ C_𝒫 for all 0 ≤ k ≤ 20}. For ρ ∈ 𝒫 and ε ∈ 2^{−ℕ₀} (macro `\sdyadic`, L269):
ρ_ε(t) := ρ(ε^{−2} t).

**𝐁** (L1108–1110): 𝐁 : V ⊗ V → 𝔤 is "the linear map uniquely determined by the relation"
⟨𝐁(u ⊗ v), h⟩_𝔤 = ⟨u, ρ_*(h) v⟩_V (for all h ∈ 𝔤). Skew-symmetric (footnote at L1101).

**Casimir maps** (`prelim:def-Casimir-induced`, L3303–3313). (u_a) and (v_m) orthonormal bases of
𝔤 and V; Cov_𝔤 := u_a ⊗ u^a, Cov_V := v_m ⊗ v^m (summation convention; indices raised with the
inner product, so u^a = u_a). For A ∈ 𝔤, Φ ∈ V:
- Cov^𝔤_𝔤(A) := [u^a, [u_a, A]] (the Killing map of BC23, Def. 2.23);
- Cov^𝔤_V(A) := 𝐁(v_m ⊗ ρ_*(A) v^m);
- Cov^V_𝔤(Φ) := ρ_*(u_a) ρ_*(u^a) Φ;
- Cov^V_V(Φ) := ⟨v_m, Φ⟩_V v^m = Φ.
(Subscript: the space whose basis is used; superscript: the space acted on.) G-covariance of all
four is `prelim:lem-G-covariance` (L3323–3326), a lemma.

**Renormalisation constants** (`main:def-renormalization-constant`, L1758–1770). For ρ ∈ 𝒫,
ε ∈ 2^{−ℕ₀}:
- σ²_{ρ,ε} := ∫_0^1 ρ_ε(t)² / (8πt) dt;
- C_ρ := ∫_0^∞ (∫_0^t ρ_ε(s) ds) ρ′_ε(t) / (8πt) dt;
- C^A_ρ := C_ρ (Cov^𝔤_𝔤 + Cov^𝔤_V) − (1/8π) Cov^𝔤_V ∈ End(𝔤);
- C^Φ_{ρ,ε} := (−σ²_{ρ,ε} + C_ρ) Cov^V_𝔤 + (dim V + 2) σ²_{ρ,ε} Id_V − 𝖬 ∈ End(V)
  (𝖬 = the mass, frozen `S.mass`; "we have absorbed the mass term", L1715).

**Parameter hierarchy** (L2491–2526). Informally
0 < δ_loss ≪ 1/r ≪ κ ≪ δ₁ = δ₂ ≪ θ ≪ θ′ ≪ λ ≪ λ₁ ≪ λ₂ ≪ 1; "first choose a sufficiently small
ϰ > 0", then λ₂ = ϰ, λ₁ = ϰ², λ = ϰ⁴, θ′ = ϰ⁸, θ = ϰ¹⁶, δ₁ = δ₂ = ϰ³², κ = ϰ⁶⁴, r = ϰ^{−128},
δ_loss = ϰ²⁵⁶. Then T₀ = T₀(ϰ) "sufficiently small depending on" these. "Finally" 𝔞, γ₀, γ₁, γ₂,
ε₀ with ε₀ ≪ δ_loss, λ₂ ≪ 𝔞 ≪ γ₁ − 4 ≪ γ₀ − 2 ≪ 1, γ₂ = 3. "Once all these constants are chosen,
choose some δ_step small enough so that it satisfies the requirements of all the lemmas and
propositions in this paper." Definition of the time scales (L1987): 0 < ε₀ ≤ 10^{−10},
0 < δ_step ≤ T₀. Proof of the theorems (L15367): "Fix δ_step small enough so that
Prop. `prop:modified-iteration-uniform-bounds`, Lemma `le:linear_mod_conditional_moments`, and
Prop. `prop:det-time-energy-bound` apply". Ruling R-010: "for all sufficiently small values,
nested in the source's order, as indicated in Section 3". `thm:global_hard` (L2227): "all
explicit and implicit constants may depend on the parameters from (e:small_constants) and
(e:constants_global_iteration)". L1049: "we will always assume that κ is sufficiently small".

## 2. Uses in the definitional closure

| # | Use | Objects | Notes |
|---|---|---|---|
| U1 | noise approximations ξ_{B,ε}, ζ_{B,ε} (L1692–1701, Stream E) | ρ ∈ 𝒫, ε ∈ 2^{−ℕ₀}, ρ′_ε | kernel ρ′_ε(t − s) |
| U2 | SYMH-ε (L1712–1720, Stream E) | C^A_ρ, C^Φ_{ρ,ε}, 𝐁 | in SYMH-ε the constants are "entirely arbitrary" G-covariant endomorphisms (L1706); the theorems use those of Def. L1758 (L1706–1707) |
| U3 | item (i) of both theorems (L1942, L2231; R-008) | 𝒫, the ε-limit along 2^{−ℕ₀}, C^A_ρ, C^Φ_{ρ,ε} | "for every ρ ∈ 𝒫" (R-008): 𝒫 must be nonempty |
| U4 | 𝖤 (L1963–1967, Stream B) | r, γ₁, γ₂ = 3 | |
| U5 | T^{(1)}, T^{(2)} (L1986–1998, Stream B) | ε₀, δ_step, r, γ₀ (and T₀ via δ_step ≤ T₀) | horizon of the global norms in item (v) of `thm:global_hard` |
| U6 | both theorems | κ (𝒞^{−κ}, ℐ_T, ‖·‖_{cov,−κ}, global norms) | constants C(A₀, Φ₀, κ, p), C(κ, p) |

## 3. Questions for the authors

Each comes with a recommendation; the answers below are recorded as ruling R-027 (reserved on #11).

**C1 (𝒫, constants, operators)**

- **Q1 (domain of ρ).** The source has ρ ∈ C^∞([0, ∞) → [0, 1]). Recommendation: ρ : ℝ → ℝ
  smooth on all of ℝ (`ContDiff ℝ (⊤ : ℕ∞) ρ`), with the conditions imposed on [0, ∞) only. This
  is equivalent up to the irrelevant values on (−∞, 0): every source ρ extends by 0 (it vanishes
  on [0, 1]) and every Lean ρ restricts. It avoids one-sided derivatives (`iteratedDerivWithin`).
  The L^∞ bound is read as sup over t ≥ 0 of |ρ^{(k)}(t)|, and ρ′ ≥ 0 on [1, 2] literally
  (`0 ≤ deriv ρ t`).
- **Q2 (C_𝒫 and nonemptiness).** Is C_𝒫 = 1000! fixed (recommendation: the literal
  `Nat.factorial 1000`, as "fixed throughout the article"), or a parameter "sufficiently large"?
  And should a nonemptiness theorem `(MollifierClass).Nonempty` be frozen with the class (as a
  `DRAFT_SORRY` anchor, proof by `smoothTransition`)? Recommendation: yes, since R-008 (i)
  quantifies over every ρ ∈ 𝒫.
- **Q3 (ε).** ε ∈ 2^{−ℕ₀}. Recommendation: define ρ_ε, σ²_{ρ,ε} and C^Φ_{ρ,ε} for every real ε
  (no restriction in the definitions), and restrict to ε = 2^{−k}, k ∈ ℕ, where the theorems take
  the limit (Stream E / the final statements). Alternatively index by k : ℕ throughout.
- **Q4 (Casimir maps without choice of a basis).** Options: (a) definitions take an orthonormal
  basis as an argument (`OrthonormalBasis ι ℝ 𝔤`, any finite ι), plus a frozen theorem that the
  value does not depend on it, and C^A_ρ, C^Φ_{ρ,ε} use Mathlib's `stdOrthonormalBasis`;
  (b) use `stdOrthonormalBasis` directly (simplest; the value is basis-independent, but the
  definition hides a choice); (c) basis-free formulas (⟨Cov^𝔤_V(A), h⟩ = tr(ρ_*(h) ρ_*(A)) etc.),
  which an audit must then match to the source by a proof. Recommendation: (a), the literal
  source formulas with the basis explicit.
- **Q5 (ρ′_ε and the ε in C_ρ).** Confirm ρ′_ε = (ρ_ε)′ (finding 1). Recommendation: define C_ρ
  literally with ε (`cRho ρ ε`), as the source formula does, and leave the ε-independence as a
  provable fact (not needed for the statements).
- **Q6 (𝐁 owner and encoding).** Recommendation: Stream C freezes 𝐁 as a bilinear map
  `V →ₗ[ℝ] V →ₗ[ℝ] 𝔤` (𝐁(u ⊗ v) written 𝐁 u v), defined through `InnerProductSpace.toDual`, so
  Stream E reuses it. Mathlib's `TensorProduct` is possible but buys nothing here.

**C2 (parameters)**

- **Q7 (order of choice).** Which order does R-010 mean: the textual order (ϰ, then T₀, then
  𝔞, γ₀, γ₁, ε₀, then δ_step) or the ≪-order of L2524 (γ₀ − 2, then γ₁ − 4, then 𝔞, then ϰ, then
  T₀, ε₀, δ_step)? They differ because λ₂ = ϰ ≪ 𝔞. Since only γ₀, γ₁, ϰ (via κ, r), ε₀, δ_step
  survive in the statements (finding 5), the question is whether γ₀, γ₁ are chosen before or
  after ϰ.
- **Q8 (ε₀: "for all small" or "there exists").** `pr:admissible_timescale` gives one ε₀
  ("there exists a choice"); the hierarchy says ε₀ ≪ δ_loss. Is `thm:global_hard` claimed for all
  sufficiently small ε₀ (R-010 literally), or for some ε₀ (with δ_step then for all sufficiently
  small)? This changes item (v), whose norms use T^{(1)}, which contains ε₀.
- **Q9 (encoding of "for all sufficiently small, nested").** Recommendation: the theorems carry a
  prefix of nested `Filter.Eventually` quantifiers in punctured right neighbourhoods, e.g.
  `∀ᶠ γ₀ in 𝓝[>] 2, ∀ᶠ γ₁ in 𝓝[>] 4, ∀ᶠ ϰ in 𝓝[>] 0, ∀ᶠ ε₀ in 𝓝[>] 0, ∀ᶠ δ in 𝓝[>] 0, …` (order
  per Q7, Q8), with κ := ϰ⁶⁴ and r := ϰ^{−128} substituted. "∀ᶠ x in 𝓝[>] a, P x" is exactly
  "there is c > a such that P x for all x ∈ (a, c)", and each inner threshold may depend on the
  outer variables. The bounds ε₀ ≤ 10^{−10} and δ_step ≤ T₀ are then automatic. The
  proof-side parameters are left out (finding 5). Consequence for Stream B: 𝖤 and T^{(1)},
  T^{(2)} take their parameters as explicit real arguments, so Stream B need not wait for C2.
- **Q10 (what C2 freezes).** With Q9, C2 needs no new frozen definitions, except possibly
  `kappaOf ϰ := ϰ ^ 64` and `rOf ϰ := ϰ ^ (-128 : ℤ)` (or the substitution done inline). Its
  deliverable would be a ruling fixing the prefix, used when the theorems are drafted.
  Recommendation: record the prefix as a ruling now; decide on the two abbreviations with the
  theorem drafts.

### Author answers (Bjoern Bringmann, 2026-11-17; ruling R-027, GitHub trace on the source-notes PR)

Bjoern Bringmann: "For Q 1-5, go with your recommendations." That is:

- **Q1:** ρ : ℝ → ℝ, `ContDiff ℝ (⊤ : ℕ∞) ρ`, with the conditions of 𝒫 imposed on [0, ∞) only;
  L^∞ bound as sup over t ≥ 0 of |ρ^{(k)}(t)|; ρ′ ≥ 0 on [1, 2] literally (`0 ≤ deriv ρ t`).
- **Q2:** C_𝒫 is the literal `Nat.factorial 1000`; a nonemptiness theorem for 𝒫 is frozen with
  the class (`DRAFT_SORRY`, proof via `Real.smoothTransition`).
- **Q3:** ρ_ε, σ²_{ρ,ε} and C^Φ_{ρ,ε} are defined for every real ε; the restriction to
  ε = 2^{−k}, k ∈ ℕ, is made where the theorems take the limit.
- **Q4:** option (a): the Casimir maps take an orthonormal basis as an explicit argument (any
  finite index type), with a frozen theorem that the value does not depend on the basis;
  C^A_ρ and C^Φ_{ρ,ε} use `stdOrthonormalBasis`.
- **Q5:** ρ′_ε = (ρ_ε)′ confirmed; C_ρ is defined literally with ε (`cRho ρ ε`), its
  ε-independence left as a provable fact outside the statements. Further source evidence (found
  by the pre-approval audit, F7; checked against the source): L1775–1776 (C_ρ "does not depend on
  ε … the two instances of ρ_ε … can be replaced by ρ"), L7677 ("ρ′_ε is its time-derivative"),
  L11882 (ρ′_ε(s) ≲ ε^{−2}), L17545 (C_ρ recovered with ρ′_ε(t)).

Bjoern Bringmann, on Q6: "For Q 6, encode \bil as a linear map from the tensor product of V
with itself to the Lie algebra." That is:

- **Q6:** 𝐁 is a linear map `V ⊗[ℝ] V →ₗ[ℝ] 𝔤` (Mathlib's `TensorProduct`), owned and frozen
  by Stream C and reused by Stream E. Construction checked in a scratch probe (deleted): the
  trilinear form (u, v, h) ↦ ⟪u, ρ_*(h) v⟫ lifted with `TensorProduct.lift` of a
  `LinearMap.mk₂`, composed with the Riesz map `(InnerProductSpace.toDual ℝ 𝔤).symm`
  (via `LinearMap.toContinuousLinearMap`). The defining relation
  ⟪𝐁(u ⊗ₜ v), h⟫ = ⟪u, ρ_*(h) v⟫ and the uniqueness of 𝐁 under it (`TensorProduct.ext'` +
  `ext_inner_right`) both hold by short `simp` proofs. Needs the extra import
  `Mathlib.LinearAlgebra.TensorProduct.Basic` (add it to the root if not already in the root
  closure, R-019).

Bjoern Bringmann, on Q7: "For Q7, pick \varkappa first and then \gamma_0,\gamma_1."
Clarification (raised with the author, same day): with ϰ first, the relation
λ₂ = ϰ ≪ 𝔞 ≪ γ₁ − 4 ≪ γ₀ − 2 of L2524 bounds γ₁ − 4 and γ₀ − 2 *from below* in terms of ϰ, so
γ₀, γ₁ cannot then be "for all sufficiently close to 2, 4" (a nested `∀ᶠ γ₀ in 𝓝[>] 2` after
ϰ would include γ₀ − 2 ≲ ϰ, outside the hierarchy). Note that the nested prefix in the ≪-order
(`∀ᶠ γ₀, ∀ᶠ γ₁, ∀ᶠ ϰ, …`) describes the same set of admissible tuples as "ϰ first, then γ₀, γ₁
in a window above a ϰ-dependent bound"; only the description differs. Bjoern Bringmann:
"Q7 clarification, okay, maybe pick \gamma_0, then \gamma_1, and then \varkappa." That is:

- **Q7 (final):** the order of choice is the ≪-order of L2524: first γ₀ (close to 2), then γ₁
  (close to 4, depending on γ₀), then ϰ (small, depending on γ₀, γ₁; this also covers
  λ₂ = ϰ ≪ 𝔞 ≪ γ₁ − 4 with the proof-side 𝔞 in between), with κ = ϰ⁶⁴, r = ϰ^{−128}.
  T₀ (after ϰ) drops out of the statements (finding 5).

Bjoern Bringmann, on Q8: "For Q8, go with "there exists"." That is:

- **Q8:** `thm:global_hard` is claimed for **some** ε₀ (as in `pr:admissible_timescale`,
  L13392–13394), not for all sufficiently small ε₀. Placement in the prefix (confirmed with
  Q9): after ϰ, γ₀, γ₁ (ε₀ may depend on them; ε₀ ≪ δ_loss = ϰ²⁵⁶) and before
  δ_step ("independent of δ_step"), i.e. `… ∃ ε₀, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧ ∀ᶠ δ in 𝓝[>] 0, …`,
  keeping the range 0 < ε₀ ≤ 10^{−10} of `main:def-time-scales` (L1987) on the witness.

Bjoern Bringmann, on Q9: "Q9, yes, I am happy with this nested encoding." That is:

- **Q9:** "for all sufficiently small values, nested in the source's order" (R-010) is encoded
  by nested `Filter.Eventually` quantifiers over punctured right neighbourhoods `𝓝[>] a`, in
  the order of Q7, with the existential ε₀ of Q8 in place. Proof-side parameters (𝔞, T₀, …)
  do not appear in the statements. Consequence for Stream B: 𝖤, T^{(1)}, T^{(2)} take their
  parameters as explicit real arguments, so Stream B need not wait for C2.

Resulting prefix for `thm:global_hard` (confirmed, Q7–Q9):
`∀ᶠ γ₀ in 𝓝[>] 2, ∀ᶠ γ₁ in 𝓝[>] 4, ∀ᶠ ϰ in 𝓝[>] 0, ∃ ε₀, (0 < ε₀ ∧ ε₀ ≤ 10 ^ (-10 : ℤ)) ∧
∀ᶠ δ in 𝓝[>] 0, …` with κ := ϰ ^ 64, r := ϰ ^ (-128 : ℤ), γ₂ := 3, δ_step := δ.
For `thm:global_soft` (only κ enters; same encoding, form to be fixed with the theorem draft):
`∀ᶠ κ in 𝓝[>] 0, …`.

Bjoern Bringmann, on Q10: "Freeze abbreviations". That is:

- **Q10:** C2 consists of the prefix ruling (Q7–Q9) **and** two frozen `@[expose]` definitions,
  `kappaOf (ϰ : ℝ) : ℝ := ϰ ^ 64` (κ = ϰ⁶⁴) and `rOf (ϰ : ℝ) : ℝ := ϰ ^ (-128 : ℤ)`
  (r = ϰ^{−128}), which the theorem statements use instead of inline substitution. Proposal:
  freeze them in the same candidate batch as C1 (one pre-approval audit, one approval number),
  in their own module next to the C1 definitions; exact names and docstrings fixed in the
  candidate.

All questions Q1–Q10 are answered.

## 4. Lean design sketches (elaborated in a scratch probe; not candidates)

```lean
-- 𝒫 (Q1, Q2)
def MollifierClass : Set (ℝ → ℝ) :=
  {ρ | ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ t ∈ Set.Ici (0 : ℝ), ρ t ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ρ t = 0) ∧ (∀ t ∈ Set.Icc (1 : ℝ) 2, 0 ≤ deriv ρ t) ∧
    (∀ t ∈ Set.Ici (2 : ℝ), ρ t = 1) ∧
    ∀ k ≤ 20, ∀ t ∈ Set.Ici (0 : ℝ), |iteratedDeriv k ρ t| ≤ (Nat.factorial 1000 : ℝ)}

noncomputable def rhoEps (ρ : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ := fun t => ρ (ε ^ (-2 : ℤ) * t)

noncomputable def sigmaSq (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, rhoEps ρ ε t ^ 2 / (8 * Real.pi * t)

noncomputable def cRho (ρ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ),
    (∫ s in (0 : ℝ)..t, rhoEps ρ ε s) * deriv (rhoEps ρ ε) t / (8 * Real.pi * t)

-- 𝐁 (Q6, answered: on the tensor product); ⟪𝐁 (u ⊗ₜ v), h⟫ = ⟪u, ρ_*(h) v⟫ holds by `simp`
noncomputable def bilForm (S : YMHSetting n 𝔤 V) : V ⊗[ℝ] V →ₗ[ℝ] (𝔤 →ₗ[ℝ] ℝ) :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (fun u v => (innerₛₗ ℝ u).comp
        ((ContinuousLinearMap.apply ℝ V v : (V →L[ℝ] V) →L[ℝ] V).toLinearMap.comp S.ρStar))
      (by intros; ext; simp) (by intros; ext; simp)
      (by intros; ext; simp [inner_add_right]) (by intros; ext; simp [inner_smul_right]))

noncomputable def bil (S : YMHSetting n 𝔤 V) : V ⊗[ℝ] V →ₗ[ℝ] 𝔤 :=
  ((InnerProductSpace.toDual ℝ 𝔤).symm.toLinearEquiv.toLinearMap.comp
    (LinearMap.toContinuousLinearMap : (𝔤 →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (𝔤 →L[ℝ] ℝ)).toLinearMap).comp
    (bilForm S)

-- Casimir maps (here with `stdOrthonormalBasis`, option (b) of Q4)
noncomputable def casimirGG (S : YMHSetting n 𝔤 V) (A : 𝔤) : 𝔤 :=
  ∑ a, S.bracket (stdOrthonormalBasis ℝ 𝔤 a) (S.bracket (stdOrthonormalBasis ℝ 𝔤 a) A)
noncomputable def casimirVG (S : YMHSetting n 𝔤 V) (Φ : V) : V :=
  ∑ a, S.ρStar (stdOrthonormalBasis ℝ 𝔤 a) (S.ρStar (stdOrthonormalBasis ℝ 𝔤 a) Φ)
```

`Real.smoothTransition` lives in `Mathlib.Analysis.SpecialFunctions.SmoothTransition`, which the
root module does not import yet (a nonemptiness theorem's draft would add it to the root, R-019).

## 5. Pitfalls (for the drafts and the audit)

- **Junk values.** σ²_{ρ,ε} and C_ρ: the integrands vanish near t = 0 (ρ_ε = 0 on [0, ε²]) and
  ρ′_ε is supported in [ε², 2ε²], so both integrals are honest (no junk 0 from non-integrability,
  no 1/0); the audit should confirm integrability for ρ ∈ 𝒫. For ε = 0, ρ_ε ≡ ρ(0) = 0 (junk,
  harmless if the theorems use only dyadic ε). `deriv` is 0 off differentiability (harmless, ρ
  smooth). `iteratedDeriv k ρ` agrees with the k-th derivative for smooth ρ.
- **Binder scope.** `∫ t in …, a * b / c` extends to the right: the `rfl` bracket check of the
  Playbook applies to σ², C_ρ and the operators.
- **Operator types.** `S.mass : V →L[ℝ] V`, `S.ρStar : 𝔤 →ₗ[ℝ] V →L[ℝ] V`, `S.bracket` is
  `→ₗ`. C^Φ_{ρ,ε} naturally lands in `V →L[ℝ] V`; C^A_ρ in `𝔤 →ₗ[ℝ] 𝔤` or `𝔤 →L[ℝ] 𝔤` (choose
  what Stream E's SYMH-ε predicate consumes; coordinate on #20).
- **dim V** is `Module.finrank ℝ V` (a natural number cast to ℝ).
- **Parameters.** `(ϰ : ℝ) ^ (-128 : ℤ)` (zpow), not the real power, to keep r = ϰ^{−128} literal
  and avoid `0 ^ (−x)` junk (harmless anyway for ϰ > 0).
