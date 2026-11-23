# Section 7 exact statement audit

The pinned source is `Yang-Mills_Global.tex` revision `54eeb35`, SHA-256
`ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c`.
A-019 and R-034 record Sky Cao's approval of the statement types and
source interpretations. This freeze carries the three unaffected statements. The exact Lean block has SHA-256
`7c0326b47818f740da42a91256e27f058df44ffce854ae0b2dda380fdbfa95f3`.
[Author's candidate text](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7105359486)

Independent Claude Opus sessions `e59dbda4-643c-4df3-a215-22046b5ec299` and
`1c7fb2ca-8a27-47fc-97d5-1236e2f5edf5` reconstructed the source statements and compared
the exact types with their frozen dependencies. The reviews passed these three
statement types and found zero excess premises. The lead verified the
time-zero propagation and positive-base-time conventions against R-032
items 8 and 11 in the author's original trace.
[R-032 author trace](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7084245436)

| Anchor | Exact export | Elaborated ABI SHA-256 |
|---|---|---|
| `solution_spaces_hoelder_v1` | `YangMillsGlobal.Section7Draft.solution_spaces_hoelder` | `8a9e846b23eb01ac43710fead78ccd9b20b5f712dc7d48d6d6c6db83c8c5f7d1` |
| `sol_different_regularities_weights_v1` | `YangMillsGlobal.Section7Draft.sol_different_regularities_weights` | `ea7c66638b7edf94946da42d61337a970effd90bb2d05dc91e2684c4d256b8c7` |
| `curvature_pointwise_in_time_bound_v1` | `YangMillsGlobal.Section7Draft.curvature_pointwise_in_time_bound` | `8a3c531a0f8d93c90b5f3b643adccffa182cc2ce1ba578dfa351bc29c7772587` |

Each declaration body is the single manifest-authorized draft proof. Its
provider is quarantined. The declaration type is byte-identical to the
corresponding type in the approved candidate. The three focused builds and
the importing examples at the approved types checked the elaborated exports.

## Solution-space Hölder regularity

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `𝔤` | SOURCE | L8214 |
| 2–4 | `NormedAddCommGroup`, `InnerProductSpace ℝ`, `FiniteDimensional ℝ` on 𝔤 | TYPING | – |
| 5 | `E` | SOURCE, generalized | Y and Y^{(a)}, L8248, L8261. S7-3 |
| 6–7 | `NormedAddCommGroup E`, `NormedSpace ℝ E` | TYPING | – |
| 8 | `α` | SOURCE | L8299 |
| 9 | `η` | SOURCE | L8299 |
| 10 | `β` | SOURCE | L8299 |
| 11 | `c` | SOURCE | reading of "t ≪ M⁻²", L8299. S7-1 |
| 12 | `m : ℕ` | SOURCE | L8299 |
| 13 | `hη : -2 < η` | SOURCE | L8299, open endpoint |
| 14 | `hη' : η ≤ 0` | SOURCE | L8299, closed endpoint |
| 15 | `hβ : 0 ≤ β` | SOURCE | L8299 |
| 16 | `hβ' : β ≤ 2` | SOURCE | L8299 |
| 17 | `hm : m ≤ 8` | SOURCE | L8299 |
| 18 | `hc : 0 < c` | SOURCE | S7-1 |
| 19 | `act` | SOURCE, generalized | ρ_Y, L8214. S7-3 |
| 20 | `B`, arbitrary | STANDING, generalized | L8207. S7-2 |
| 21 | `T` | STANDING | L8207 |
| 22 | `j` (M = 2^j) | SOURCE | L8299. R-032 (4) |
| 23 | `φ` | SOURCE | L8299 |
| 24 | `0 < T` | STANDING | L8207 |
| 25 | `T ≤ 1/128` | STANDING | L8207 |
| 26 | `lowDyadicScale T ≤ 2^j` | SOURCE | L8299 |
| 27 | vanishing on `Icc 0 T` for `t < c/M²` | SOURCE | L8299. S7-1, S7-4 |

**Bin counts:** SOURCE 18, STANDING 4, TYPING 5, RULED 0, EXCESS 0 (27 binders).

## Solution-space regularity and weight comparison

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1–4 | `𝔤` and its 3 instances | SOURCE (𝔤) / TYPING (instances) | L8214 |
| 5–7 | `E` and its 2 instances | SOURCE, generalized (E) / TYPING (instances) | L8261. S7-3 |
| 8 | `α₁` | SOURCE | L8319 |
| 9 | `α₂` | SOURCE | L8319 |
| 10 | `η₁` | SOURCE | L8319 |
| 11 | `η₂` | SOURCE | L8319 |
| 12 | `c` | SOURCE | "t ≳ N⁻²", L8319. S7-1 |
| 13 | `hη₁ : η₁ ≤ 0` | SOURCE | L8319 |
| 14 | `hη₂ : η₂ ≤ 0` | SOURCE | L8319 |
| 15 | `hαη : α₁+η₁ ≤ α₂+η₂` | SOURCE | L8320 |
| 16 | `hη : η₂ ≤ η₁` | SOURCE | L8320 |
| 17 | `hc : 0 < c` | SOURCE | S7-1 |
| 18 | `act` | SOURCE, generalized | S7-3 |
| 19 | `B` | STANDING, generalized | L8207. S7-2 |
| 20 | `T` | STANDING | L8207 |
| 21 | `j` | SOURCE | L8320. R-032 (4) |
| 22 | `φ` | SOURCE | L8320 |
| 23 | `0 < T` | STANDING | L8207 |
| 24 | `T ≤ 1/128` | STANDING | L8207, essential via L8337 |
| 25 | `N_lo ≤ 2^j` | SOURCE | L8320 |
| 26 | vanishing on `Ioc 0 T` for `t < c/N²` | SOURCE | L8320. S7-4 |

**Bin counts:** SOURCE 17, STANDING 4, TYPING 5, RULED 0, EXCESS 0 (26 binders).

## Pointwise curvature bound

| # | Binder | Bin | Citation |
|---|---|---|---|
| 1 | `n` | STANDING | the YMH setting |
| 2 | `𝔤` | STANDING | the YMH setting |
| 3 | `V` | STANDING | the YMH setting |
| 4–9 | instances on 𝔤 and V | TYPING | – |
| 10 | `S` | STANDING | – |
| 11 | `k` | SOURCE | "k ≥ 0", L8415 |
| 12 | `T` | STANDING | L8207 |
| 13 | `t` | SOURCE | L8415 |
| 14 | `B` | STANDING | L8207, L7659 |
| 15 | `0 < T` | STANDING | L8207 |
| 16 | `T ≤ 1/128` | STANDING | L8207 |
| 17 | `IsYMFlowOn S (Ioc 0 T) B` | STANDING, generalized (no initial datum A₀) | L7659 |
| 18 | `t ∈ Ioc 0 T` | SOURCE | L8415 |

**Bin counts:** SOURCE 3, STANDING 9, TYPING 6, RULED 0, EXCESS 0 (18 binders).

## Proof obligations

- The first two providers assemble the landed weighted-space estimates.
  The Hölder proof passes from `timeHolderLrENorm` to `timeRegLrENorm` and sums
  over the words of the approved order.
- The curvature provider needs the all-order covariant scalar kernel bound at
  positive base time and the curvature equation representation. The existing
  order-zero estimate supplies the zero-curvature case.
## Held linear evolution statements

The source review of §8 identified a separate background requirement for
the linear evolution estimates under Assumption B. Sky approved holding the
two evolution statements for their revised types. The freeze carries the two
solution-space statements and the all-orders curvature statement.
[Author's scope finding](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7106899691)
