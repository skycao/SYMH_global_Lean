# Section 10 exact statement and dependency review

The source is `Yang-Mills_Global.tex`, revision `54eeb35`, SHA-256
`ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c`.
Approval A-018 and ruling R-033 bind
[the exact draft](https://github.com/skycao/SYMH_global_Lean/issues/107#issuecomment-7089748298),
SHA-256 `43ac6c495632c640ac047544b9d5878ea775f79ca50a9ffeb6d6dd68bde49a15`.
Each frozen file preserves the declaration signature and namespace from that draft.

| Anchor | Export | Elaborated ABI SHA-256 |
|---|---|---|
| `remark_curl_square_expectation_smoothB_v1` | `YangMillsGlobal.Section10Draft.remark_curl_square_expectation_smoothB` | `c2adebe5a6da414d4a75d8bf7188d21bd5d7117e5861a2913264e78ada896664` |
| `curl_square_expectation_smoothB_v1` | `YangMillsGlobal.Section10Draft.curl_square_expectation_smoothB` | `0e1cb82dda4e3c62334aaa4ef9c7122281be941cc13a7b035f56bbc17b25746d` |
| `uh_estimate_lem_v1` | `YangMillsGlobal.Section10Draft.uh_estimate_lem` | `e58163ce850bd9d0db08e97b388e597dee46e66af5540d2ff8f5c899db0563dd` |
| `uh_derivative_estimate1_v1` | `YangMillsGlobal.Section10Draft.uh_derivative_estimate1` | `c119e7ae912bbbc80deb7edf453694bbee560cb8e493941b111e8b90fedb7be8` |
| `uh_derivative_estimate2_v1` | `YangMillsGlobal.Section10Draft.uh_derivative_estimate2` | `0c1ed249edad637f3adfdce078dbd2fe658ce1371e8f0cc6e0d80c687464f375` |
| `cross_term_expansion_v1` | `YangMillsGlobal.Section10Draft.cross_term_expansion` | `36e6cd213e9e218bd16650ae00fbfc59384c255ddf448f68b28294d3d9f8cb69` |
| `phi_cross_term_estimate_v1` | `YangMillsGlobal.Section10Draft.phi_cross_term_estimate` | `a14def0e418859e05c1017d9884dcb2c717d63ccd96bd5d45eddaff24efc0536` |
| `decay_mechanism_fluctuations_v1` | `YangMillsGlobal.Section10Draft.decay_mechanism_fluctuations` | `b2d78ded3b839b6c4888c4f7c66513ac5ecbb9dd33105d535a4bb8c21d163755` |
| `curl_square_fluctuations_v1` | `YangMillsGlobal.Section10Draft.curl_square_fluctuations` | `5c31014b59e3c518cd13761bc37cfcb0499673d56210d9766671dc93fa53eeec` |
| `centered_curl_square_fluctuations_v1` | `YangMillsGlobal.Section10Draft.centered_curl_square_fluctuations` | `c8943faecaa39096aa9af0bf156e91928b4e497fffe59983f4f1702a51d89f51` |

The independent statement reviewers were Claude Opus
`d7b68174-99c7-449b-b3fb-671f528576b0` for statements 1–5 and
`2676ea4c-29ce-4a35-aa7e-513a96dba157` for statements 6–10.
Both reviewed the exact signatures against the pinned source and the frozen definitions.
`n`, `𝔤`, `V` and their normed inner product and finite-dimensional instances fix
the source setting and its carriers. In each theorem, `S` supplies that standing setting.
Related binders appear together below when they implement the same source premise.

## 1. `remark_curl_square_expectation_smoothB` (L12462–12468)

| Binder | Class | Citation / note |
|---|---|---|
| `S` | STANDING | setting |
| `haσ : a ≤ σ`, `hσt : σ ≤ t` | SOURCE | the formula runs over [0, t_st], [t_st, t] (L12465); weakened to `≤` |
| `hta : t ≤ a+2` | STANDING | t ≤ 2 (L12455); also the kernel horizon T = 2 |
| `B`, `Bm` | SOURCE | `Bm σ` encodes F_B(t_st−) (L12465) |
| `hBm : IsYMFlowOn (Icc a σ) Bm` | RULED | smooth on [0,2] (L12455); R-033 "smooth start" |
| `hBmB : Bm = B on Ico a σ` | TYPING | links the left branch to B |
| `hB : IsYMFlowOn (Icc σ t) B` | SOURCE | F_B(t_st+) branch |
| `p₀`, `hp₀` | STANDING | 𝔭 is the flat kernel (L4076, L12552) |

- **Outlet:** ∫ₓ 2∫ₐᵗ∫ᵧ p₀ Σᵢ|∇ᵢF|² equals the four-term difference, matching L12465 with the factor 2.
- **Truth check:**
  - ∫ᵧ p₀ = ∫ₓ p₀ = 1, because the flat kernel is unique, symmetric and preserves constants. So the left side is 2∫ₐᵗ‖∇F‖².
  - In two dimensions, |∇^*F|² = Σᵢ|∇ᵢF₁₂|² = Σᵢ twoFormNorm(∇ᵢF)².
  - The energy identity d/dt‖F‖² = −2‖∇^*F‖² holds on each closed branch.
  - All integrands are continuous and bounded, so the Bochner junk value 0 is never hit. Degenerate cases (a = σ, σ = t, a = t) also hold.
- Result: **TRUE**, EXCESS 0.

## 2. `curl_square_expectation_smoothB` (L12450–12460)

Quantifiers `∃ C₁, ∀ᶠ C₀, ∃ C, ∀ …`: C₁ comes before C₀, as the remark requires at L12463 ("C before (t−t_st)⁻¹ doesn't depend on the Gronwall constant"). The C₀ placement follows RULED R-032 (19).

| Binder | Class | Citation / note |
|---|---|---|
| `Ω, mΩ, 𝓕, P, W`, `IsCylindricalWiener` | STANDING | the noise ξ (L1871) |
| `0 ≤ a` | TYPING | W is only constrained for times ≥ 0 |
| `a < σ` | STANDING | t_st > 0 (L12424) |
| `σ < t`, `t ≤ a+2`, `x` | SOURCE | t ∈ (t_st, 2], x ∈ 𝕋² (L12455) |
| `hB : IsYMFlowOn (Icc a (a+2)) B` | SOURCE | smooth on [0,2], no jump (L12455) |
| `q`, `hq` | STANDING | 𝔮_B (L1453) |
| `p₀`, `hp₀` | STANDING | 𝔭 |
| `K`, `hK` | TYPING | names curl/div at time t of 𝔮_B(s,y;t,·)v (L12458 left side) |
| `X`, `hX` | TYPING | X is the curl/div of the linear object, defined by the pathwise integral (R-015), with the semigroup property used at t_st since B has no jump |

- **Outlet:** `E|X₀|² + E|X₁|²` equals E|curl|² + E|div|² at L12458. The three right-hand terms match their constants, powers, Gronwall factors, curvature norms and intervals: `C₁(t−σ)⁻¹`; `(σ−a)^{4/3}(t−σ)^{−1/3}` with Gr over [a,σ] and (1+𝓕_{σ,0})²; `(σ−a)^{1/2}(t−σ)^{1/2}` with Gr over [a,t] and (1+𝓕_{t,0})².
- **`hX` can be satisfied:**
  - W has continuous paths of uniform order.
  - K(r) converges smoothly as r → a+, because B is smooth at a.
  - So the defining limit exists almost surely and the theorem is not vacuous.
- Result: **TRUE** (by the source proof), EXCESS 0.

## 3. `uh_estimate_lem` (L12523–12527, jump setting of L12423–12434)

Quantifiers `∀ᶠ C₀, ∀ p ≥ 2, ∃ C, ∀ …`: SOURCE, with C depending on p.

| Binder | Class | Citation / note |
|---|---|---|
| `a < σ` | STANDING | L12424 |
| `a < t ≤ a+2` | SOURCE | t ∈ (0,2] |
| `hBm : IsYMFlowOn (Ioc a σ) Bm`, `Bm = B on Ioo a σ` | STANDING | flow on (0,t_st), singular start allowed (L12425) |
| `hB : IsYMFlowOn (Icc σ (a+2)) B` | STANDING | flow on [t_st+, 2] (L12425) |
| L¹L^∞ norm of F_B on [a,t] `≠ ⊤` | RULED | R-033, finiteness kept where integrability is concluded |
| `qm`, `hqm` | STANDING | 𝔮 before t_st |
| `κ ∈ (0,1/2)`, `Q`, `hQ` | TYPING | 𝔮 after t_st via the semigroup at t_st (L12434); κ is an artifact of the frozen propagation predicate and harmless for smooth u₀ |
| `h` measurable, ‖h‖_{L²(Ioc a σ)} = 1 | RULED | L12525; L² forcing per R-033 |
| `hu` (Duhamel) | TYPING | defines u_h from `e:uh_equ` |

- **Outlet:**
  - The bound ⨆_{s∈(a,t]} (s∧σ−a)^{−1/p}‖u(s)‖_{L^p} ≤ C · Gr over [a,t] (C₀) · (1+𝓕_{t,0}) matches L12527, with C₀ and not 2C₀.
  - The two integrability conjuncts are conclusions, not hypotheses, so they add no excess.
  - Both integrability conjuncts are true. Joint measurability of Q in y follows from uniqueness of the propagation, so Q is the composed smooth kernel. The a.e.-in-x clause follows from the L¹ bound of 𝔮 (Gronwall over L¹L^∞, finite by hypothesis) and Tonelli.
- Result: **TRUE**, EXCESS 0.

## 4. `uh_derivative_estimate1` (L12528–12534)

Quantifiers `∀ᶠ C₀, ∀ α β l, 0<α<1, 0<β, 0<l≤½, ∃ C, ∀ …`: SOURCE (L12528). Here `l` is the source's λ.

| Binder | Class | Citation / note |
|---|---|---|
| `a<σ<t≤a+2`, `x` | SOURCE | t ∈ (t_st, 2], x |
| `hBm`, `hqm` | STANDING | only [0,t_st] is used |
| `p₀`, `hp₀` | STANDING | 𝔭 |
| `h` smooth on `Icc a σ` | RULED | R-033 smooth forcing for derivative parts |
| ‖h‖ = 1 | SOURCE | L12525 |
| `hu` | TYPING | Duhamel definition of u_h |

- **Outlet:**
  - The weights `(s−a)^{−α}(t−s)^β` on the left and `^{−α+l}`/`^{β−l}` on the right match the source.
  - The right side uses ⨆_y|F_{Bm}| + (t−s)^{−½}‖h(s)‖_{L²}, with Gr over [a,σ] (2C₀) and (1+𝓕_{σ,0})², as at L12530–12533.
- Result: **TRUE**, EXCESS 0.

## 5. `uh_derivative_estimate2` (L12536–12539)

The binders are the same as in item 4, and the classification is identical.

- **Outlet:** the left weight (s−a)^{−1/4}(t−s)^{1/2} is the square of s^{−1/8}(t−s)^{1/4}. The right side is C(σ−a)^{1/8}(t−a)^{1/8} with Gr over [a,σ] (2C₀) and (1+𝓕_{σ,0})³, as at L12538.
- **Derivation check:** take α = ¼, β = ½, λ = ⅜ in item 4.
  - The F term is at most σ^{1/8}t^{1/8}‖F‖_{L¹L^∞} ≤ σ^{1/8}t^{1/8}𝓕.
  - The h term, by Cauchy–Schwarz, is at most (∫s^{1/4}(t−s)^{−3/4})^{1/2} ≲ σ^{1/8}t^{1/8}.
  - This gives exponent 3.
- Result: **TRUE**, EXCESS 0.

## Shared binders (all five)

| Binder | Class | Citation |
|---|---|---|
| `∀ᶠ C₀ in atTop, ∃ C` (`∃ C` only in phi) | RULED | C₀ is the fixed Gronwall constant (L663, L12432); a larger C₀ keeps the kernel bounds true. "There exists some constant C" comes before "for any p" (L13138, 13161, 13187, 13229), so C is uniform in p, κ and a, as the source says. |
| `Ω, 𝓕, P, W`/`Wh`, `IsCylindricalWiener` | TYPING | The noise ξ. Using only the gauge or only the Higgs component is a projection of the joint noise. |
| `0 ≤ a` | TYPING | Times must be nonnegative to index the `ℝ≥0` filtration. |
| `a < σ < t ≤ a + 2` | SOURCE | Time window: t ∈ (tstop, 2] (L13138 etc.) and tstop > 0 (L12424). Dropping tstop ≤ 1 makes the statement more general, and it stays true: the integral bound at L13221 holds for any tstop. |
| `IsYMFlowOn (Ioc a σ) Bm`, `Bm = B` on `Ioo`, `IsYMFlowOn (Icc σ (a+2)) B` | STANDING | L12425: a gradient flow on (0, tstop) and (tstop, 2] that may jump from B(tstop−) to B(tstop+). The interval open at `a` allows the curvature singularity at time 0 (L12448). |
| `twoFormL1LinfNorm … ≠ ⊤` (all except phi) | RULED (R-033) | Present exactly where the statement also concludes integrability. It retains the bound and its integrability conclusions at finite curvature norm. |
| `qm` and `IsCovHeatKernelCurv` / `IsCovHeatKernel` | TYPING | The kernels q_B (gauge) and p_B (Higgs) on the pre-jump flow. |
| `κ ∈ (0, ½)`, `u₀`, `Q`/`Pg` propagation | TYPING | Encodes the kernel across the jump: semigroup at tstop (L12434), then propagation by e^{(t−σ)Δ^F_{B(σ+)}} (L13141). The starting data `qm(s−a, y; σ−a, ·)v` is smooth, so any κ in range works and the consumer chooses it. |
| `AEStronglyMeasurable U`, L²-limit `Tendsto … noisePathIntegral` | RULED (R-033) | U is the stochastic integral as a jump field with two L² windows. The statements are at fixed parameters; the transfer to the stopped law in §11 is a separate obligation. |
| `2 ≤ p` | SOURCE | "for any p ≥ 2". |

## Per declaration

**`cross_term_expansion`** (L13136–13157)
- `k`: SOURCE (k ∈ [2], L13138).
- `j`: TYPING / RULED. R-033 reads the pairing at L13143 by curvature slot: `⟨F¹²_B(t), (∇^k Z)_j⟩`.
  - The source pairs a 2-form with a one-form, so this is the only way to type it.
  - The consumer at L15196 needs ⟨F¹², curl v⟩ with curl v = ∇¹v² − ∇²v¹, which is the case (k, j) = (0, 1) minus the case (1, 0).
- `K`: TYPING. The derivative ∇^k_{B(t)} is moved inside the kernel (L13151).
- Outlet `C p^{1/2} Gr_t(C₀F_B) (σ−a)^{1/2} ‖∇_B F_B(t)‖_{L²}`: matches L13142.
  - p^{1/2} is the first-chaos hypercontractivity rate.
  - The proof's Gr_t(2C₀) bound on the second moment becomes Gr_t(C₀) after the square root, because `gronwallFactor` is exp(C₀·N).
  - `Σ_i |covDTwoForm i F|²` is ‖∇_B F_B‖², up to a constant for the twoFormNorm convention.
- No centering is needed: a first-chaos variable has mean zero.

**`phi_cross_term_estimate`** (L13159–13182)
- `φ₀` with `ContDiff`: SOURCE ("smooth function", L13161).
- `IsRepresentedBy u₀ φ₀` and the propagation `φ`: TYPING. φ(t−σ) = e^{(t−σ)Δ_{B(σ+)}}φ₀.
- No Gr factor and no finite-curvature hypothesis. This is consistent with the source: the proof only uses the diamagnetic bound |p_B| ≤ p (L13175), which needs no curvature integrability.
- Outlet `C p^{1/2} (σ−a)^{1/2} ‖φ(t−σ)‖_{L⁶}³`: matches L13165.

**`decay_mechanism_fluctuations`** (L13185–13224)
- `F` with `MemLp F ⊤`: SOURCE plus TYPING. The source says "any 𝔤-valued F" (L13187); the printed ‖F‖_{L^∞} is implicitly finite, and `MemLp` also supplies measurability.
- `U 0` and `U 1` are the source's components 1 and 2.
- The Wick product is written as `X − E X`. This is exact, because the expression lies in the second chaos.
- Outlet `C p Gr_t(2C₀F_B) (σ−a)^{1/2} ‖F‖_∞`: matches L13190. p is the second-chaos rate. The proof's Gr_t(4C₀) for the squared kernel norm (L13217) becomes Gr_t(2C₀) after the square root.

**`curl_square_fluctuations`** (L13227–13261)
- `k`: SOURCE (k ∈ [2], L13229).
- `K`: TYPING. The kernel is ∇^k_{B(t)} applied to Q, one component at a time (L13243).
- Outlet `C p Gr_t(2C₀F_B)(1+𝓕_{[σ,t],1})² (σ−a)^{1/2}(t−σ)^{-1}`: matches L13232.
  - The factor (1+𝓕)²(t−σ)^{-1} is the square of the k = 1 derivative bound at L12440.
  - `curvNorm … σ t 1` is 𝓕_{[tstop, t], 1}, with weights measured from σ.

**`centered_curl_square_fluctuations`** (companion; consumers at L15188 and L15288)
- The statement is not in the paper, as R-033 notes. Both consumers apply the k-wise lemma to ‖curl v‖², but the centered curl square also contains the cross term ⟨∇¹v², ∇²v¹⟩. That cross term needs the same kernel bound, which this companion supplies.
- The outlet equals the curl_square outlet, which is exactly what L15191 and L15291 use.
- `K x s y v 0 = ∇⁰(Qv)¹ − ∇¹(Qv)⁰`: TYPING; this is curl.
- `K x s y v 1 = −covCodiff(Qv)`: TYPING. It is the paired curl/divergence kernel, the same convention as the frozen `CurlSquareExpectationSmoothB`.

## Does the codifferential component block source use?

No. The hypothesis does require the consumer to build U with a second component, −d*_B v(t, ·), and to prove its L² convergence. That costs no new mathematics:
1. **Convergence:** the d*_B entry is one covariant derivative of Q, like the curl entry. Its L² convergence follows from the same Itô-isometry step and the same bound (L12440, k = 1), using t − s ≥ t − σ > 0.
2. **Smoothness gate:** `pairKernel` drops any matrix entry that is not a test function, and it works in an arbitrary orthonormal basis of `OneFormVal 𝔤`. If the d*_B entries were not smooth, they could therefore corrupt component 0. They are smooth in y, like the curl entries, because Q(s, ·; t, x) is smooth for s < σ < t.
3. **Isolation:** once every entry is a test function, component 0 of `noisePathIntegral` depends only on the curl entries. So `U 0` is exactly the curl field, and the estimate, which concerns `U 0` only, is unaffected by the second component.
4. **Reuse:** the §11 consumer also uses the expectation lemma, which has the same paired kernel. One paired field U can serve both lemmas.

## Frozen-file checks

The ten targeted builds and imported exact-type examples passed using the pinned
node-local toolchain. Each axiom report contains the allowed `sorryAx` and only
standard Lean axioms alongside it. The frozen-anchor guard confirmed one authorized
placeholder in each theorem and checked the registered provider quarantines.

```text
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: PASS
PROOF_STATUS: FROZEN_UNPROVED
```

## Dependency graph review

The separate review `claude-opus:4d962c74-bf7b-4e68-8c1f-27ed9166a498` checked 16 changed nodes, 29 relevant
edges and nine inventory items, including context. The three displays in
`le:uh_bound` now have individual statement records. The pre-cut weighted-energy
step uses the first display, and the third display specializes the second and applies
time Hölder. The two Section 11 applications still point to the centered curl
companion. Its source-gap note and the separate stopped-law obligations are retained.
The reviewed graph gate passed after regenerating the dashboard.
