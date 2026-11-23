# Exact statement audit for seven estimates in §§7–8

The pinned `Yang-Mills_Global.tex` revision is `54eeb35`, SHA-256
`ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c`.
R-037 and A-020 record Sky Cao's exact approval. The extracted Lean blocks
matched both posted SHA-256 values. Each frozen theorem type and namespace
matches its approved candidate. [§7.2 packet](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7112451242)
[Revised §7 and §8.4 packet](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7112457141)

Independent Claude Opus audits `1454351e-3401-4a46-bd0c-21ff0f4d01df`,
`b33d5d4e-7cd3-4ffa-a944-84ec227e1813`, and
`6c1dad6d-8923-437f-8ae7-d2482dd76858` checked the mixed-kernel,
linear-evolution, and §8.4 declarations respectively. They checked the
project-owned predicates and norm definitions against the printed statements
and adopted interpretations. All seven passed declaration fidelity with zero
excess inputs. The lead checked R-032 items 11 and 12 from the author trace.
[R-032 author trace](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7084245436)

| Source contract | Exact export | Elaborated ABI SHA-256 |
|---|---|---|
| `eq:qB-mixed-no-s` | `YangMillsGlobal.Section7Draft.qB_mixed_all_derivatives_no_s` | `28415d921ed4f94ef555dbc5c7482c574e5939f852dd0104fa3c5f8304f57b28` |
| `eq:qB-mixed-with-s` | `YangMillsGlobal.Section7Draft.qB_mixed_all_derivatives_with_s` | `598ecfe0655d51c15068b2cf7881b9800dcda091ffc753c354e454e628c95e30` |
| `local:eq-linear-evolution-sol-1` | `YangMillsGlobal.Section78Draft.linear_evolution_sol_one` | `892cd688f8fa4902df0ab6a24db91ca013ebbd781cb96285d0e93f750e719ee8` |
| `local:eq-linear-evolution-sol-2` | `YangMillsGlobal.Section78Draft.linear_evolution_sol_two` | `68e4d61e79712cec3bb38c974faf18d14318036db62e69e386236e64db5bc145` |
| `local:eq-trichotomy-e2` | `YangMillsGlobal.Section78Draft.trichotomy_two` | `97b287ea612ee4da728b8d19c45ce7774a276b54acbb3e3f02a2d4ca7ac419fc` |
| `local:eq-trichotomy-e3` | `YangMillsGlobal.Section78Draft.trichotomy_three` | `dd8c8cde75d88386231f2a6f2d21697de37836a12b379ace7a2cf2323366dd50` |
| `object:lem-duhamel-approximation-no-F` | `YangMillsGlobal.Section78Draft.duhamel_approximation_no_F` | `c2e3c460668b91388492b17893f7899da9c622da1d879cb1e9e405b1a3395ddd` |

Each module built under the pinned toolchain. The importing examples checked
the approved type and printed the three standard axioms and the single
manifest-authorized `sorryAx` for each draft. Each draft imports its own
quarantined provider through a plain import. The reviewed dependency graph
binds the exact ABI and manifest, and the graph's Lean planning fields remain
at their initial status.

## Mixed kernels

The binder surface is common to the two displays. The word with a source time
derivative adds the outer `none` letter on the source word. The dagger action
differs by a sign per spatial letter and gives the same operator norm. The
cutoff and uncut kernel variants retain the same Gaussian rate.

| Bin | Inputs | Basis |
|---|---|---|
| SOURCE (14) | `k,m,s,t,x,y,i`, `s<t`, `t≤T`, two lag bounds, dyadic floor, output parabolic order and source word length | L8441–8459 and L2553 |
| STANDING (8) | `S,T,0<T,T≤1/128,B`, `IsYMFlowOn`, `χ` and cutoff class membership | L8207, L2485, R-037 |
| TYPING (14) | `n,𝔤,V` and six normed-space instances, output and source words, dyadic index, `q,p` | L8214, L8220–8223, L4716–4724 |
| RULED (9) | eventual `C₀`, `0<s`, reference and actual mollifiers and their class memberships, low-order or reference-profile guard, two kernel predicates | R-032 (11), (12), (19), R-028 (4), R-037 |
| EXCESS (0) | — | — |

The Gaussian rate `c>0` is chosen before the orders and profiles. The estimate
constant follows the orders and profiles and precedes the flow and arguments.
The source supports the Gaussian rate through the bounds at L4345 and the
proof at L4896–4909.

## Linear evolution

| Bin | First display | Second display | Basis |
|---|---|---|---|
| SOURCE (7 each) | `α,η,η≤0,α+η≤-2/r,j`, dyadic floor, `h₀` | `α,η,η≤0,α+η≤-κ,j`, dyadic floor, `u₀` | L8691–8699 |
| STANDING (8 each) | `S`, eventual `ϰ`, cutoff and class membership, horizon and its two bounds, rough-start background and flow predicate | Same | L2485–2509, L7659–7660, L8207 |
| TYPING (13 and 11) | `n,𝔤,V` and six normed-space instances, `A₀,u₀,v`, representative predicate | `n,𝔤,V` and six normed-space instances, `A₀,v` | R-014, R-021 (5), L6236–6243 |
| RULED (3 each) | eventual `C₀`, finite loss, class-`2κ` propagation | Same | R-032 (19), R-037, F-78a, F-78b |
| EXCESS (0) | — | — | — |

The temporal block equals the positive-time propagation multiplied by the
dyadic cutoff. The second display keeps the right-hand covariant norm at
class `κ`. F-78a identifies the remaining proof of doubled curvature weights
needed for existence and uniqueness in class `2κ`.

## Section 8.4

| Bin | Duhamel comparison | Trichotomy e2 | Trichotomy e3 |
|---|---|---|---|
| SOURCE | `η` and both bounds, `j,φ`, dyadic floor (6) | `η₁` and both bounds, `c>0` and its bound, `Q` and equivariance, `j,l,k,W,g`, three dyadic floors, two scale relations, support condition, direction `i` (19) | `L` and equivariance, `j,k,g`, two dyadic floors, separated-scale relation, direction `i` (9) |
| STANDING | `n,𝔤,V,S`, eventual `ϰ`, `T,A₀,B`, both horizon bounds, flow predicate, loss bound (12) | Same (12) | Same (12) |
| TYPING | Six normed-space instances (6) | Same (6) | Same (6) |
| RULED | eventual `C₀`, cutoff and class membership, `q,p',p` and their predicates (8) | eventual `C₀`, cutoff and class membership, shared `p` and its predicate, then separate `q,p'` and their predicates under the two variants (8) | eventual `C₀`, cutoff and class membership, `p',p` and their predicates (6) |
| EXCESS | 0 | 0 | 0 |

Source inputs are in L10288–10293 for the Duhamel comparison and L10129–10146
for the trichotomy estimates. The standing premises encode Assumption B
at L9184–9190. R-028 (4) and R-032 fix kernel and cutoff conventions.
The horizon witness follows the cutoff and precedes the exponents and maps.
F-8c records the additional dyadic floor check needed for the shorter-horizon
step in the e2 proof.

```text
DECLARATION_FIDELITY: PASS
DRAFT_ALLOWLIST: PASS
PROOF_STATUS: FROZEN_UNPROVED
```
