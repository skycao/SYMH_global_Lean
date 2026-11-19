# Stage 1 proof plan for smooth Yang–Mills flow (#43)

The target is A-010, `existsUnique_isSmoothYMFlowFrom`. Construct the flow on
the trivial bundle over the frozen period-`2π` torus. For local existence use
flat DeTurck heat flow and a matrix ODE. For continuation bound the connection
in its original gauge. Prove uniqueness directly in that gauge, on arbitrary
compact time intervals, so the provider for #44 can use it at a positive time.
All proposed declarations below are internal. Sizes are estimates of Lean
proof lines and exclude shared prerequisites.

## 1. Local existence in temporal gauge

Write `D_j = covD S.bracket B j`, `v(B) = -covDivCurvature S B` and
`w(U) = Σ_j ∂_j U_j`. In this note, subscripts 0 and 1 on spatial quantities
index the two members of `Fin 2`. The temporal connection component is
written separately. DeTurck flow adds `D_i w(U)` to `v_i(U)`. Expanding
the frozen operators gives `∂t U = ΔU + N(U)`, with

```text
N_i(U) = Σ_j (2[U_j, ∂_j U_i] − [U_j, ∂_i U_j] + [U_j, [U_j, U_i]]).
```

This sign is determined by the minus sign in `covDivCurvature`. The spatial
second derivatives other than the Laplacian and the terms involving
`[div U,U_i]` cancel. This is the zero-background specialization of the
paper's DeTurck equation. See the pinned source L2905–2948, L6369–6373,
L6389–6393 and L18484–18492, and [Oh, §4](https://arxiv.org/abs/1210.1558).

Let `H_t` be convolution with the periodized Gaussian of total mass one.
On `C^k(𝕋²,E)` use the sum of sup norms of all lift derivatives through
order `k`, for a finite-dimensional real normed coefficient space `E`.
Prove completeness by closedness of differentiation under uniform
convergence using the fundamental theorem along coordinate segments. Use
`H_0 = id`, `‖H_t‖_{C^k→C^k} ≤ 1` and
`‖H_t‖_{C^k→C^{k+1}} ≤ C_k(1+t^{-1/2})`. A useful construction is Gaussian
convolution on the periodic lift over `ℝ²`. The integral of each absolute
kernel derivative is bounded by `C_m t^{-m/2}` by scaling. Prove approximate
identity and commutation with lift derivatives. Show
`U(t)=H_t A+∫₀ᵗ H_{t-s}N(U(s))ds` and the classical equation are equivalent
at the asserted regularity by differentiating `H_{t-s}U(s)) and then by
the fundamental theorem. For #44, test a distribution at positive time
against the translated periodized kernel. Its Fourier series and all
spatial derivatives converge uniformly. The finite-order bound in
`IsDistribution` permits testing the series term by term and identifies
the result with the frozen `heatFlow`. Track the factor `(2π)⁻²` using
the unnormalized volume in `IsRepresentedBy`.

For the Picard step take `X=C([0,δ];C¹(𝕋²,OneFormVal 𝔤))`. On a ball
of radius `R≥1`, the polynomial has `C⁰` bound `C_S R³` and
`C¹→C⁰` Lipschitz bound `C_S R²`. For `‖A‖_{C¹}≤M`, choose
`R=2(1+M)` and `0<δ≤1` so that `C C_S R²(δ+2√δ)<1/4`.
The Volterra operator maps the closed ball to itself and has contraction
constant less than 1. Convolution continuity at the diagonal follows by
splitting off a tail bounded by `C(ε+2√ε)`. A componentwise sup bound by
`M` in the Lean interface changes the chosen radius by a fixed finite factor.

For smooth `A`, prove persistence on this same interval, including
`t=0`. One route uses translation equivariance and differentiability of
the fixed point with respect to the datum in `C¹`. The fixed point
equation is smooth in the datum and path, with derivative in the path
`id − D(KN)` invertible by a Neumann series, where `K` is heat
convolution in time. The strict contraction on a slightly larger ball
gives a local smooth solution map by the Banach implicit function theorem.
Apply it to the smooth `C¹)-valued map `y ↦ A(·+y)`. Equivariance
identifies derivatives of this solution map with all spatial derivatives
of `U`, continuous in time with values in `C¹`. With this spatial
regularity differentiate the mild formula in each `C^m`. Writing
`F(t)=N(U(t))`, its integral term has derivative
`F(t)+∫₀ᵗ H_{t-s} ΔF(s) ds`, which is continuous up to both endpoints.
The PDE then determines all mixed time/space derivatives. For the
first joint within derivative, split an increment into a time
increment at the shifted spatial position and a spatial increment at
the old time. The time contribution satisfies the integral equation
for the PDE and its continuous integrand gives the required
first-order remainder estimate. Iterate with
`contDiffOn_succ_iff_fderivWithin` on the convex time slab, then pass
from every finite order to `C^∞`. A spatial differentiation argument
with tame derivative estimates is another implementation of this
persistence step.

To remove the added term, solve
`∂t g=g ι(w(U))`, `g(0,x)=1`, in real matrices. For each `x`, the
linear ODE has a smooth solution on the full slab. Smoothness in `x`
can be obtained by differentiating its ordered integral series, uniformly
on compact slabs. At each finite derivative order, the differentiated
products grow at most polynomially in the series index times an
exponential, and the simplex integrals supply the factorial denominator.
The frozen exponential characterization and subgroup closure imply
`g(t,x)∈G`. Step coefficients give products of exponentials in `G`.
The linear integral equation and Gronwall give uniform convergence
for step approximations. Use the closedness of the orthogonal group in
matrices and then `S.isClosed_G`.

To obtain a Lie-algebra-valued gauge transform, first prove that
`g ι(X) g⁻¹` is in `range ι` by conjugating the one-parameter
exponential subgroup. Also prove `(∂_j g)g⁻¹ ∈ range ι` for a
differentiable `G)-valued path by taking the limit of powers of the path
increment at scale `1/m`, using the matrix exponential limit for
`1+X/m+o(1/m)` and closedness. Alternatively, for this ODE alone,
differentiate `g⁻¹∂_j g`. It solves the embedded Lie-algebra ODE
`Q'_j=∂_j w+[Q_j,w]`, `Q_j(0)=0`, so the spatial logarithmic
derivative belongs to the range without the path lemma. The inverse of
`ι` on its finite-dimensional range is linear and continuous.

Set `B=g•U` by the matrix formula in `IsSmoothGaugeActionConn`.
The temporal component of the transformed spacetime connection is
`Ad_g w − (∂t g)g⁻¹=0`. The spatial curvature and covariant
derivative transform by conjugation. The identity
`F_{ti}=∂t U_i−D_i w` and its conjugation prove the frozen Yang–Mills
equation for `B`. Since `g(0,·)=1`, `B(0)=A`. The same transformation
identities with a prescribed temporal component are used in #44.

## 2. Uniform continuation in two dimensions

Set `f=F_{01}` and `L=∂t−Σ_j D_j²`. The signs of the frozen operators
give `∂t B=(-D₁ f,D₀ f)`, `Lf=0`, and `[D_i,D_j]u=[F_{ij},u]`.
Differentiate Ad-invariance along `exp(tι X)` to get that
`ad_X` is skew-adjoint. In particular
`(∂t−Δ)|u|²=2⟨u,Lu⟩−2Σ_j|D_j u|²`. These match the curvature and
commutator identities in the pinned source near L2997–3065 and
L3164–3166. [Råde, 1992](https://doi.org/10.1515/crll.1992.431.123)
is the source of the classical global well-posedness result. The bounds
below give the continuation argument directly in the fixed trivialization.

Commuting one derivative with `L` gives
`[L,D_i]u=2Σ_j[F_{ij},D_j u]`. The term involving
`Σ_j D_j F_{ij}` cancels with the time derivative of the connection.
Commuting twice gives terms `[Df,Df]` and `[f,D²f]` with finite universal
coefficients. In detail,

```text
L(D_i D_k f) = 2Σ_j ([D_i F_kj, D_j f]
                        + [F_kj, D_i D_j f] + [F_ij, D_j D_k f]).
```

Let `β` bound the bilinear bracket, `m₀=‖f(0)‖∞`,
`u₁=Σ_i|D_i f|²` and `u₂=Σ_{i,k}|D_iD_k f|²`. The norm identity
and Young give

```text
(∂t−Δ)|f|² ≤ 0
(∂t−Δ)u₁ ≤ C β m₀ u₁
(∂t−Δ)u₂ ≤ C β (1+m₀) u₂ + C β u₁².
```

Here `C` may be chosen universally from the finite sums. Scalar
comparison follows from positive mass-one heat convolution and Duhamel,
first for a nonpositive forcing and then for the integrating factor for
`∂t−Δ−a` with a constant nonnegative forcing bound. On `0≤t≤H`
this gives `‖f‖∞≤m₀`, `‖u₁‖∞≤e^{Cβm₀H}‖u₁(0)‖∞=:m₁²` and
`‖u₂‖∞≤e^{Cβ(1+m₀)H}(‖u₂(0)‖∞+CβH m₁⁴)=:m₂²`. These bounds
hold on every existing closed solution interval contained in `[0,H]`.

By the time equation, with `a₀=max_i ‖A_i‖∞`,
`max_i‖B_i(t)‖∞≤a₀+Hm₁`. Differentiating the time equation uses
`∂_j D_k f=D_jD_k f−[B_j,D_k f]`, hence
`max_{i,j}‖∂_j B_i(t)‖∞≤a₁+H(m₂+β(a₀+Hm₁)m₁)` with
`a₁=max_{i,j}‖∂_j A_i‖∞`. In particular the local lifespan for
restarting at a smooth slice has a positive lower bound depending on
`S,A,H`. To exclude a finite maximal time `L`, take `H>L`,
restart at `r<L` with `L−r<δ/2`, choose an existing solution past
`r`, and glue on the overlap by smooth uniqueness. Using a switching
time strictly inside the overlap makes smoothness and the equation local
at every join. Equivalently take the supremum of achievable closed
interval lengths and use the same restart to contradict finiteness.
Compatible arbitrarily long compact solutions define the global flow
by their common values. Define any extension for negative times and
prove the frozen `Ici 0` smoothness locally within that set.

## 3. Shared smooth uniqueness on a closed interval

For `B,B'` on `[a,b]` set `p=B−B'`, `e=f−f'`,
`D=D_B`, `D'=D_{B'}`, and let `J(u₀,u₁)=(-u₁,u₀)`.
Subtract the time and curvature equations:

```text
p_t = J((D_j e + [p_j,f'])_j)
e_t = Σ_j (D_j² e + D_j[p_j,f'] + [p_j,D'_j f']).
```

Use the energy `E(t)=∫(|p|²+|e|²)`. Periodic integration by parts
and skew-adjointness move `D_j` off `[p_j,f']`, giving dissipation
`−2∫Σ_j |D_j e|²`. Apply Young to the cross terms with `D_j e` and
bound the remaining terms by `C E`, where `C` depends on `β` and the
compact-slab sup bounds of `f'` and `D'f'`. No derivative of `p`
is needed. The fundamental theorem extends the interior inequality to
the endpoints in its integral form. With `B(a)=B'(a)`, their spatial
derivatives agree there, so `E(a)=0`. Gronwall gives zero energy, and
continuity plus full support of torus volume gives pointwise equality.
Applying the interval result on each finite interval proves the
uniqueness conjunct of A-010. It also applies to the restriction of
the #44 flows to `[r,T]` for any `0<r<T` where their values agree.

## 4. Proposed helper boundaries

In the Lean snippets, `MeasureTheory` and `Set` are open and
`Conn 𝔤` abbreviates `Torus2 → OneFormVal 𝔤`.
`ConnC1Bound M A` is `(∀ x, ‖A x‖ ≤ M) ∧
∀ x j, ‖torusPartial j A x‖ ≤ M`. The setting and finite-dimensional
inner-product instances are the same as the anchor. `divFlat` is the
sum of ordinary spatial partials. The proposed `flatLap u x` is
`∑ j : Fin 2, torusPartial j (torusPartial j u) x` for any real normed
coefficient space, and `covLap S A u x` replaces those partials by
`covD S.bracket A j`. The proposed `deturckNonlinear` is the polynomial
`N` from §1, collected in `OneFormVal 𝔤` by `WithLp.toLp 2`.
`IsDeTurckOn S I U` uses the regularity and derivative convention of
`IsYMFlowOn`, replacing the derivative by `deturckRhs S (U t) x`, where
`deturckRhs S A x = -covDivCurvature S A x + WithLp.toLp 2 (fun i =>
covD S.bracket A i (divFlat A) x)`. The proposition bodies in the Lean
block were checked in scratch against the sealed imports.

| Proposed helper | Proposed module under `YangMillsGlobal/YMFlow/` | Interface and dependencies | Lines |
| --- | --- | --- | --- |
| `torusLiftCalculus`, `torusCkComplete` | `TorusCalculus`, `TorusCk` | For finite-dimensional real `E`, lift partials through the projection, commute smooth derivatives, differentiate at time endpoints within slabs, and obtain Banach spaces under the indicated norms. Depends on frozen torus and calculus. | 250–550 |
| `flatHeatBounds`, `flatHeatDuhamel` | `FlatHeat/Kernel`, `FlatHeat/Duhamel` | For `t>0`, mass, positivity and derivative bounds in §1. For smooth data and forcing continuous into each `C^m) on a compact slab, the Duhamel formula is equivalent to the forced heat equation with the same datum. Depends on torus calculus. Fourier identification can be separate for #44. | 450–900 |
| `deTurckExpand` | `DeTurck/Equation` | Cancellation for a `C²` connection in §1. Uses mixed partial and bracket identities. | 90–160 |
| `deTurckPicardSmooth` | `DeTurck/SmoothLocal` | Uniform `C¹` lifespan and joint endpoint smoothness from §1. Uses the preceding three entries. | 270–550 |
| `smoothMatrixGaugeODE`, `gaugeCovariantFlow` | `Gauge/MatrixODE`, `Gauge/FlowCovariance` | For a smooth Lie-algebra coefficient and initial identity, obtain a smooth `G`-valued solution of the right-multiplied ODE. For a smooth spacetime connection and gauge transport `F_{ti}=Σ_j D_jF_{ji}`. Uses lift calculus, frozen gauge matrix formula, group closure and finite-dimensional ODE. | 400–850 |
| `undoDeTurckSmooth`, `yangMillsLocalSmooth` | `LocalSmooth` | Translate a given DeTurck flow on a closed interval into a frozen flow with the same datum. Compose with local DeTurck existence for the uniform lifespan. Uses the preceding two entries. | 70–150 |
| `curvatureEvolution2d` and commutators | `Curvature2d` | For a smooth frozen flow, prove the two-component time equation, scalar curvature evolution, skew-adjointness and commutators in §2. Uses lift calculus and frozen Lie-algebra data. | 230–450 |
| `scalarHeatComparison`, `smoothFlowC1Bound` | `FlatHeat/Comparison`, `ContinuationBounds` | Scalar upper bound for reaction and forcing constants `c,d≥0`, then uniform `C¹` bounds for a frozen flow. Uses positivity, Duhamel and `Curvature2d`. | 200–380 |
| `covariantIntegralByParts` | `CovariantIntegral` | For spatial `C¹` functions establish the paired integral identity in §3. Uses periodic FTC and skew-adjointness. | 120–240 |
| `isYMFlowOn_Icc_unique` | `SmoothUniqueness` | Compact-interval result in §3. Uses `Curvature2d`, periodic integration by parts and Gronwall. Designed independently of the local existence module and both quarantined providers. | 230–500 |
| `yangMillsGlobalSmooth` | `GlobalSmooth` | Starting from any smooth datum, exhaust the half-line using `yangMillsLocalSmooth`, `ContinuationBounds` and `SmoothUniqueness`. The provider combines existence with compact uniqueness. | 170–350 |

```lean
-- deTurckExpand
∀ (A : Conn 𝔤), ContDiff ℝ 2 (A ∘ torusProj) →
  ∀ x, deturckRhs S A x = flatLap A x + deturckNonlinear S A x

-- curvatureEvolution2d
∀ (a b : ℝ) (B : ℝ → Conn 𝔤), IsYMFlowOn S (Set.Icc a b) B →
  ∀ t ∈ Set.Ioo a b, ∀ x, HasDerivAt (fun s => curvature S (B s) x 0 1)
    (covLap S (B t) (fun y => curvature S (B t) y 0 1) x) t

-- covariantIntegralByParts
∀ (A : Conn 𝔤) (u v : Torus2 → 𝔤),
  ContDiff ℝ 1 (A ∘ torusProj) → ContDiff ℝ 1 (u ∘ torusProj) →
  ContDiff ℝ 1 (v ∘ torusProj) → ∀ j : Fin 2,
    (∫ x, inner ℝ (covD S.bracket A j u x) (v x)) =
      -(∫ x, inner ℝ (u x) (covD S.bracket A j v x))

-- scalarHeatComparison
∀ (b c d M : ℝ) (q : ℝ → Torus2 → ℝ), 0 < b → 0 ≤ c → 0 ≤ d →
  ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × (Fin 2 → ℝ) => q z.1 (torusProj z.2))
    (Set.Icc 0 b ×ˢ Set.univ) → (∀ x, q 0 x ≤ M) →
  (∀ t ∈ Set.Ioo 0 b, ∀ x, deriv (fun s => q s x) t - flatLap (q t) x ≤ c * q t x + d) →
  ∀ t ∈ Set.Icc 0 b, ∀ x, q t x ≤ Real.exp (c * t) * (M + d * t)

-- isYMFlowOn_Icc_unique
∀ (a b : ℝ) (B B' : ℝ → Conn 𝔤),
  a < b → IsYMFlowOn S (Set.Icc a b) B → IsYMFlowOn S (Set.Icc a b) B' →
    B a = B' a → ∀ t ∈ Set.Icc a b, B t = B' t

-- deTurckPicardSmooth
∀ (M : ℝ), 0 ≤ M → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
  ∀ (A : Conn 𝔤), ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
    ConnC1Bound M A → ∃ U, IsDeTurckOn S (Set.Icc 0 δ) U ∧ U 0 = A

-- undoDeTurckSmooth
∀ (δ : ℝ) (U : ℝ → Conn 𝔤), 0 < δ → IsDeTurckOn S (Set.Icc 0 δ) U →
  ∃ B, IsYMFlowOn S (Set.Icc 0 δ) B ∧ B 0 = U 0

-- yangMillsLocalSmooth
∀ (M : ℝ), 0 ≤ M → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
  ∀ (A : Conn 𝔤), ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
    ConnC1Bound M A → ∃ B, IsYMFlowOn S (Set.Icc 0 δ) B ∧ B 0 = A

-- smoothFlowC1Bound
∀ (H : ℝ) (A : Conn 𝔤), 0 < H → ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (b : ℝ) (B : ℝ → Conn 𝔤), 0 < b → b ≤ H →
    IsYMFlowOn S (Set.Icc 0 b) B → B 0 = A → ∀ t ∈ Set.Icc 0 b, ConnC1Bound M (B t)

-- yangMillsGlobalSmooth
∀ (A : Conn 𝔤), ContDiff ℝ (⊤ : ℕ∞) (A ∘ torusProj) →
  ∃ B, IsSmoothYMFlowFrom S A B
```

Suggested Stage 2 order is torus calculus and periodic integration,
then curvature identities and shared smooth uniqueness in parallel
with flat heat, then local existence and continuation. Split the heat
and gauge abstractions before any module approaches 1500 lines.

## 5. Pinned API and open points

- `ContractingWith.exists_fixedPoint'`, `ContractingWith.fixedPoint_unique'`
  and completeness of `C(Set.Icc (0 : ℝ) 1, ℝ)` were checked in scratch.
  The torus `C^k` Banach spaces and weakly singular Volterra estimates
  still need their own development.
- The fixed-point persistence argument can use
  `isUnit_one_sub_of_norm_lt_one`,
  `ContDiffAt.eventually_apply_implicitFunction` and
  `ContDiffAt.contDiffAt_implicitFunction`. For the endpoint and gluing
  steps, use `contDiffOn_succ_iff_fderivWithin` and
  `contDiffOn_of_locally_contDiffOn`.
- `UnitAddTorus.mFourierCoeff`, `UnitAddTorus.mFourierCoeff_eq_integral`,
  `UnitAddTorus.hasSum_mFourier_series_L2`,
  `UnitAddTorus.hasSum_mFourier_series_apply_of_summable` and
  `UnitAddTorus.hasSum_sq_mFourierCoeff` were checked. The period is 1 and
  the cited inversion/Parseval results are scalar complex. Scale the
  coordinates and use finite-dimensional real coordinates for the frozen
  sine/cosine formula. `hasFDerivAt_tsum_of_isPreconnected` and
  `contDiff_tsum` support derivative series. There is no flat heat
  semigroup with the required kernel estimates on frozen `Torus2`.
- `AddCircle.integral_preimage`, `UnitAddTorus.integral_preimage`,
  `intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt` and
  `hasFDerivAt_integral_of_dominated_of_fderiv_le` were checked, as was
  `intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le`, which takes
  continuity on the closed interval and time derivatives in its interior.
  The product-torus integration by parts and period conversion are
  remaining project lemmas.
- `IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard`,
  `ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt`, `Matrix.exp_transpose`
  and `exp_add_of_commute` were checked. Smooth spatial dependence
  and invariance of the closed subgroup remain substantive proof steps.
- The project has `YangMillsGlobal.gronwall` in `Frozen/Prelim/Gronwall`
  and `YangMillsGlobal.add_intervalIntegral_le_mul_exp_of_le_add_intervalIntegral`
  in `Analysis/IntegralGronwall`. Use the integral helper with time origin
  shifted to the left endpoint for zero energy
  and matrix evolution. The fixed point with a heat singularity uses the
  separate Volterra estimate.

`IsYMFlowOn` requires joint `ContDiffOn` up to the initial face and
ambient `HasDerivAt` only at interior times. Carry the within-derivative
endpoint proof explicitly. The proposed route needs no change to A-010,
the space of connections, or the frozen gauge actions. The lead
orchestrator should fix the shared interval uniqueness interface before
the two Stage 2 plans are split. The Banach-space endpoint persistence
and the period-`2π` heat-kernel identification merit their own early
helper briefs.
