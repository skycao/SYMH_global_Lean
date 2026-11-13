# Source notes: §2 "Main results" (`section:main_results`, L1428–2482)

Evidence only, not a declaration. Pinned source: `Yang-Mills_Global.tex`
(sha256 `ab21a814…6b7c`). Written 2026-11-11 (session 2) by the orchestrator.

## Standing inputs that §2 uses

| Item | Source | Content |
|---|---|---|
| Setting 1.1 | `intro:assumption-setup`, L965–974 | G connected compact Lie group, Lie algebra 𝔤, Ad; Ad-invariant inner product on 𝔤; finite-dim inner product space V with orthogonal rep ρ : G → O(V), derivative ρ_*; symmetric G-invariant mass m ∈ End(V). |
| Torus | L985 | 𝕋² = (ℝ/2πℤ)²; §2.1 works on 𝕋^d, d ≥ 2 (L1438). |
| ∇_A, F_A | L1052–1065 (`e:defDA`) | ∇_{A,j} = ∂_j + ρ(A_j) on 𝒱-valued maps (𝒱 any finite-dim space with an orthogonal G-rep); F_{A,jk} = ∂_j A_k − ∂_k A_j + [A_j, A_k], characterized by [∇_j, ∇_k] = ρ(F_jk). |
| Gauge group | L1066–1078 | 𝒢 = smooth g : 𝕋² → G; 𝒢_α = closure in C^α, α ∈ (1/2, 1]; g•A = Ad_g A − dg g⁻¹, g•Φ = ρ(g)Φ. |
| YM flow | L1098 (`e:YMHF`) | ∂_t B = −∇_B^* F_B, with (∇_A^* F)_i = −∇_A^j F_{ji} (L2629–2633). |
| Parameters | L2491–2526 | Hierarchy (`e:small_constants`) 0 < δ ≪ 1/r ≪ κ ≪ … ≪ 1, all powers of one ϰ (`prelim:eq-parameters`); T₀(ϰ); global constants (`e:constants_global_iteration`); σ "small enough so that it satisfies the requirements of all the lemmas and propositions in this paper" (L2526). |
| Norm conventions | L2540–2546, L2598–2615 | ‖∇^{(k)}Φ‖ = sum of the norms over all index tuples; |Q|² = ½ Σ_{ij} |Q_ij|² for two-forms. |
| Euclidean heat kernel | L2579–2586 | 𝔭 on 𝕋^d by periodization of the Gaussian. |

## Inventory of §2

Class: **T** formal theorem/proposition/lemma (anchor candidate) · **D** definition ·
**I** informal statement (not freezable as written) · **X** relies on cited external work.

### §2.1 Covariant heat kernel estimates (L1433–1612)

| Id | Lines | Class | Notes / dependencies |
|---|---|---|---|
| `kernel:def-kernels` | 1453–1465 | D (source-characterized) | 𝔭_B, 𝔮_B = fundamental solutions of (∂_t − Δ_B)φ = 0 and (∂_t − Δ_B)ψ = 2F_Bψ. Characterized by a property → needs a frozen ∃!/well-definedness theorem before any definition (orchestrator policy). B is a smooth YM flow on [0,T], T ∈ (0,1]. |
| `def:Fnorm` | 1476–1486 | D (literal formula) | ⦀F_B⦀_{I,k} = Σ_{j≤k} (‖(t−s₀)^{(j+1)/2}∇^{(j)}F‖_{L²_tL^∞_x(I)} + ‖(t−s₀)^{j/2}∇^{(j)}F‖_{L¹_tL^∞_x(I)}). |
| `main:thm-pointwise-kernel` | 1490–1500 | T | "Combination of" Props `prop:pB-ptwise-bounds` (L4339–4346) and `prop:qB-ptwise-bds` (L4350–4359). First root candidate. |
| `main:prop-parametrix` | 1567–1578 | T | Needs parallel transport 𝔭𝔱_B (§3.2.x, `section:parallel-transport`, L3170) — an ODE solution, so another ∃! layer. x₀ within distance 1/10 of 0. |
| `main:prop-kernel-YM-connection` | 1588–1600 | **I** | Labelled "Informal" in the source ("suitably close"). Not freezable; its precise form is `prop:qB-perturb-near-YM` (L5513). |

### §2.2 Covariant local well-posedness (L1614–1919), d = 2

| Id | Lines | Class | Notes |
|---|---|---|---|
| `main:prop-YMHF-rough-data` | 1618–1634 | T | Needs C^{−κ}_x (negative-regularity Hölder–Besov), covariant Hölder norm (`defn:covariant_Holder`, L6248), 𝒢_{1−κ}, C₀/c₀ "sufficiently large/small", κ from the hierarchy. Detailed form: `pr:admissible_timescale_general` (L6286). |
| initial class ℐ_T | 1649–1658 | D | Existential over a YM flow with rough data. Remark L1662–1676 (ℐ_T = ℐ₁) cites [Rad92] (X). |
| 𝒫, ρ_ε | 1679–1690 | D (literal) | C_𝒫 = 1000!; ε dyadic (`\sdyadic`). |
| `main:def-gauge covariant-approximation…` | 1692–1701 | D | ξ_{B,ε}, ζ_{B,ε} via 𝔮_B, 𝔭_B against space-time white noise. |
| SYMH-ε, data-to-solution map 𝒮 | 1705–1720 | D | "the unique solution … provided that it exists". |
| `main:lem-gauge-covariance` | 1723–1730 | T | Proof given in §2 (L1737–1754). |
| `main:def-renormalization-constant` | 1758–1770 | D (literal) | Uses Casimir-type operators (`prelim:def-Casimir-induced`, L3303). |
| `main:thm-covariant-local` | 1795–1814 | T | Probabilistic (event E with P ≥ 1 − c⁻¹exp(−cT^{−c})); convergence in C⁰_tC^{−κ}_x. Detailed form `local:prop-main` (L9218). |

### §2.3 Global well-posedness (L1921–2251), d = 2

| Id | Lines | Class | Notes |
|---|---|---|---|
| `main:def-invnorm` | 1928–1933 | D (needs well-definedness) | Independence of the gauge choice is `lemma:invnorm-well-def` (L6622) → an ∃!/independence theorem must precede the definition. |
| `thm:global_soft` | 1940–1954 | T | The paper calls it "perhaps the most important statement". Stopping times t_m, solves SYMH on (t_m, t_{m+1}], uniform-in-time moment bounds. |
| `main:def-time-scales` | 1986–1998 | D (literal) | Depends on σ, ϱ (`\stepupperbound`), T₀. |
| `main:prop-YM-connection-decay-mechanism` | 2205–2222 | T | C, c, T "sufficiently small depending on C₁, C₂". |
| `thm:global_hard` | 2229–2249 | T | Needs the modified iteration objects (§10.3) and `defn:covariant_Holder_global` (L13364). |

### §2.4 Markov process and YMH measure (L2253–2480)

| Id | Lines | Class | Notes |
|---|---|---|---|
| `prop:limitUsualRegStruc` | 2300–2315 | T + X | "Combining the results of [CCHS22, CCHS22+]": regularity structures; external input. |
| `main:prop-gauge-equivalence` | 2352–2363 | T | Coupling of Y and Z; proved in §12 (`section:langevin`, L16579). |
| YMH measure theorem (unlabelled) | 2462–2467 | T + X | Uses Krylov–Bogoliubov, [DPZ2], strong Feller "virtually identical to [IlyaHaoYM]"; precise form `cor:main` (L18551). State space `theo:Polish` (L15690). |

## Watch items for the first root, `main:thm-pointwise-kernel`

1. Scope of constants: §2.1 "fixes" T ∈ (0,1] and B (L1440), but the constants c, C₀ and the
   implicit ≲_k constants are clearly meant to be uniform in T and B (they may depend on d,
   k and the representation data). Quantifier order to confirm: ∃ c, ∀ k, ∃ C_k, ∀ T, B, (t₀,x₀).
2. c and C₀ do not depend on k (L1491, L1495; Prop L4345 "c does not depend on k").
3. Index (k−1)∨0 in the 𝔭_B bound; Prop 4.x states k ≥ 1 with ⦀F⦀_{t₀,k−1} and the sharper
   |𝔭_B| ≤ 𝔭 at k = 0. The Theorem's k = 0 case reads (1 + 1)t₀^{−d/2}e^{−c|x₀|²/t₀}.
4. exp(C₀‖F_B‖_{L¹_tL^∞_x([0,t₀])}) is the Gr_{t₀}(C₀F) of Notation L4064 — consistent.
5. |·| on End(𝒱), End(𝒱^d): no norm is specified; all norms are equivalent up to
   dimension constants absorbed in ≲_k.
6. ∇_B^{(k)} acts in the (t₀, x₀) slot: (∂_{x_i} + ρ(B_i(t₀,x))) composed with the kernel; on
   𝒱^d componentwise. |∇^{(k)}·| = sum over index tuples (L2540–2546).
7. |x₀| for x₀ ∈ 𝕋^d is the torus distance to 0.
8. "Smooth solution B : [0,T] × 𝕋^d → 𝔤^d" — smooth up to t = 0.
9. Dimension: d ≥ 2 (L1438); 𝒱 is any finite-dim space with an orthogonal G-representation.
10. 𝔭_B, 𝔮_B appear only through their characterization (L1454–1462), which presupposes
    existence and uniqueness of solutions of the covariant heat equations for smooth data.
