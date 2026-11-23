# Exact statement audit for the eight §7.2 Schauder declarations

Bjoern Bringmann supplied the revision 2 Lean block, SHA-256
`c76ff140ccccfc84232021c3e28c0db1eaa80dca0d80d388dd1734ff4f4689fc`. Sky Cao
approved the packet and its source interpretations under A-021 and R-038.
[Approved packet](https://github.com/skycao/SYMH_global_Lean/issues/105#issuecomment-7115491330)

Independent source-first reviews covered the four unweighted and four weighted
statements. All eight passed. The lead compared each frozen type byte for byte
with its approved declaration, built its module, and checked an importing
example against the approved type. The ABI hashes bind the fully qualified
elaborated types printed by the pinned toolchain. Each importing check found
the three standard axioms and the registered draft `sorryAx`. Each theorem
has one quarantined provider and has status **FROZEN_UNPROVED**.

| Source display | Exact export | Elaborated ABI SHA-256 |
|---|---|---|
| `local:eq-covariant-Schauder-1` | `YangMillsGlobal.Section7Draft.covariant_schauder_one` | `b65168ea2ce466d578767c0f00c37a3697d15c58fe038327abb9102411a81c2a` |
| `local:eq-covariant-Schauder-2` | `YangMillsGlobal.Section7Draft.covariant_schauder_two` | `0584479aa16839fcbb3281e1993fdcc1188b2272e9dcd66cbf36d3ee48fa84fe` |
| `local:eq-covariant-Schauder-3` | `YangMillsGlobal.Section7Draft.covariant_schauder_three` | `d6de3185f065f6b417a0f65586df36123b83a4b7ce180ebdbc8d1d5575bd6bb4` |
| `local:eq-covariant-Schauder-4` | `YangMillsGlobal.Section7Draft.covariant_schauder_four` | `8a36b46cc9760d1138598be88860882ec5648400b702dc0498e68e20cc1c3bcd` |
| `local:eq-weighted-covariant-Schauder-1` | `YangMillsGlobal.Section7Draft.weighted_covariant_schauder_one` | `e0d79fecacb1815f7c3499fe5bab1ec0fccc2b84ba74421920859e0db685fd21` |
| `local:eq-weighted-covariant-Schauder-2` | `YangMillsGlobal.Section7Draft.weighted_covariant_schauder_two` | `7a2b5fa26a8d0e227841dade564469dca8d51e05655a78ed1d31bd54eb5c5546` |
| `local:eq-weighted-covariant-Schauder-3` | `YangMillsGlobal.Section7Draft.weighted_covariant_schauder_three` | `996522c7c01d628684c102fc898138f7f158add2c48b6e2c44be0e180982391a` |
| `local:eq-weighted-covariant-Schauder-4` | `YangMillsGlobal.Section7Draft.weighted_covariant_schauder_four` | `45d70ede6f97ddfa2254f2c2ee05f251af3a670b5471dbf8f8e6934c974bc228` |

## Source and binder checks

The common telescope uses the two-dimensional unified noise space. The
parameters `n`, `𝔤`, `V`, and their inner-product and finite-dimensional
instances are typing. The ambient setting and the flow from `local:eq-B`,
positive short horizon, dyadic-scale floor, and smooth cutoff class are
source or standing inputs. The eventual `C₀` and `ϰ` conventions follow
R-032. The scalar heat kernel on `V` is common to both conjuncts. Each
conjunct quantifies over its own one-form kernel. This kernel split is the
approved interpretation of L8402–8404 under R-038.

| Display | Source inputs | Ruled inputs and checks |
|---|---|---|
| Unweighted 1, L8383–8384 | `α`, `φ`, the two input orders, and the joint essential supremum | Spatial C¹ and integrability of the chosen derivative for m = 1. Finiteness on the right gives joint L¹ of `φ`. |
| Unweighted 2, L8385–8386 | `α,β,r,φ`, their printed ranges, and m < 2 + β | Joint L¹ for both input orders and both kernels. The m = 1 clause has spatial C¹ and joint L¹ of its chosen derivative. The time norm uses the primitive for β < 0. |
| Unweighted 3, L8388–8390 | `α,φ,ψ`, equivariant bilinear `Q`, and the derivative component | The product on the right controls the forcing for the m = 0 bound. |
| Unweighted 4, L8392–8394 | `α,φ,ψ`, equivariant `Q`, and the derivative component | Both fields are spatially C¹ and the differentiated forcing is jointly L¹. Equivariance gives the product rule for the same coordinate. |
| Weighted 1, L8625–8626 | `α,η,ν,φ`, their printed ranges, m < 2 + η, and the weighted joint essential supremum | Same spatial and derivative premises as unweighted 1. Integrating the weight for η > -2 supplies joint L¹ of the forcing when the right side is finite. |
| Weighted 2, L8627–8630 | `α,β,η,ν,r,φ`, their printed ranges, m < 2 + β + η, and the weighted temporal norm | Same joint L¹ and derivative premises as unweighted 2. The unweighted joint L¹ premise is sufficient for the proof. |
| Weighted 3, L8634–8636 | The equivariant product, `α,η₁,η₂,ν,φ,ψ`, and η₁ + η₂ > -2 | The weighted norms control the forcing for the m = 0 bound. |
| Weighted 4, L8637–8641 | The equivariant product, the two pairs of weights, and both strict sum bounds | Spatial C¹ and integrability of the differentiated forcing enable the product rule for each kernel. |

The reviews found zero excess inputs under the adopted source readings. In
S7-29 the derivative assumption is per coordinate. The proof moves that
derivative to the kernel and uses the original input in the time integration
by parts. The adopted global L¹ premise suffices even where a truncated or
weighted integrability argument would require less. The β = 0 representative
comparison and the curvature-free mixed-kernel inputs remain proof tasks.

Constants are chosen independently per display and are shared by both
Duhamel forms within it. Bilinear forms precede the constant where they
appear. Each display retains the prescribed loss factor and exponents.

## Source topology review

The eight approved declarations are separate Section 7 roots in
`DEPGRAPH.md`. The independent source reviewer (`claude-opus:d1e208b6-5baa-4099-bd90-a8d743086f08`)
checked each dependency and coverage entry against the printed proofs. Both
kernel forms reach their source prerequisites, including the rough
integration-by-parts and weighted partition gaps. The earlier main-theorem
applications still use their specialized nodes.
