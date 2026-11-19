# Stage 1 proof plan for initial-class flow uniqueness (#44)

The target is A-009, `isInitialClassFlow_unique`. This expands the DeTurck
argument in the pinned `Yang-Mills_Global.tex`, L6600–6617. For the local
comparison restrict both frozen flow predicates to a common input
horizon `0<b<min(T,1)`. Both flows have the same distributional
trace `A₀`. The conclusion concerns positive times, so no connection
value at time zero is used.

## 1. Weighted estimates in the original gauge

Write `f=F_{01}`, with spatial indices `0,1`. The frozen curvature is
antisymmetric by skewness of the bracket, and
`covDivCurvature = (D₁ f,−D₀ f)`. Thus the frozen two-form norm of
`F` is `|f|` and the frozen one-form norm of `covDivCurvature` is
`(Σ_j|D_j f|²)^{1/2}`. The indexed array `D_j F_{ik}` has only the
two entries `D_j f,−D_j f` in its form indices. The paper's norm
with the sum over derivative indices is equivalent with constants
in dimension two. This verifies the equivalence invoked in R-022 (9)
and in the issue. In particular, the assumption with exponent
`(2+κ)/2 = 1+κ/2` supplies `M₁` for the proof at L6610–6612.

On `(0,b]`, `∂t B=(-D₁f,D₀f)` and
`Σ_i D_i ∂t B_i=−[D₀,D₁]f=−[f,f]=0` at interior times. Hence
`∂t div B=−Σ_i[B_i,∂t B_i]`. Integrate both identities back from
`b`. Write `β` for a bound on the bracket and set, with a fixed
constant for the finite component sums,

```text
K₀ = |B(b)|∞ + 2 M₁/κ
Kdiv = |div B(b)|∞ + C β K₀ M₁/κ.
```

This gives `|B(t)|∞≤K₀ t^{-κ/2}` and
`|div B(t)|∞≤Kdiv t^{-κ}`. The time integrals are bounded by
`(2/κ)t^{-κ/2}` and `(1/κ)t^{-κ}`, respectively. The two assertions
use only the bound on the flow velocity. The curvature bound is
available in `IsInitialClassFlow` but the further approximate
Coulomb estimates in L6205–6224 are unnecessary here.

## 2. Construct the identity-trace DeTurck gauge

For a map `h(t,x)∈G` use the matrix convention
`U_i=Ad_h B_i−(∂_i h)h⁻¹`. Solve the source equation

```text
(∂t h)h⁻¹ = Σ_j ∂_j((∂_j h)h⁻¹) − Σ_j ∂_j(Ad_h B_j)
           = −div U,                 h(0,·)=1.
```

Work in `h=exp(ι Z)` for `Z` in a small ball about zero in `𝔤`.
This enforces membership in `G` by `S.mem_range_ι`. Let
`E(Z)=Ad_{exp(ι Z)}` on `𝔤` and define `K(Z)` by
`ι(K(Z)Y)=d(exp∘ι)_Z(Y)exp(−ι Z)`. The right logarithmic
differential has the Lie-algebra formula
`K(Z)Y=∫₀¹ exp(s ad_Z)Y ds`, so `K(0)=id`. One proof differentiates
`exp(sι(Z+rY))` in `r` at zero and right multiplies by
`exp(−sι Z)`. The resulting matrix solves
`J'=ιY+[ιZ,J]`, `J(0)=0`, so it equals the embedded integral by
linear ODE uniqueness. Matrix conjugation gives `E(Z)=exp(ad_Z)`
by the corresponding homogeneous ODE. Smoothness and invertibility of
`K(Z)` on a small ball follow from the formula and `K(0)=id`.
Consequently the equation for `Z` is

```text
(∂t−Δ) Z =
 K(Z)⁻¹ [ Σ_j (DK(Z)[∂_j Z] ∂_j Z − DE(Z)[∂_j Z] B_j)
           − E(Z) div B ].
```

On a fixed-radius ball of `C_t C_x^1([0,b])` centered at zero and
contained in the chart, the right side `F_B(Z)` has sup bound
`C_B s^{-κ}` and sup difference bound
`C_B s^{-κ}‖Z−Z'‖_{C_t C_x¹}`. Here `C_B` depends on the chart,
`K₀,Kdiv` and `S`. Use the flat heat semigroup `H_t` from #43.
The map `Z ↦ ∫₀ᵗ H_{t-s}F_B(Z(s))ds` gains `t^{1−κ}` in
values and `t^{1/2−κ}` in first derivatives. Both powers are positive.
Shrink the horizon so its image stays in the ball and the Lipschitz
constant is below 1. The norm is complete, for example as the closed
graph of two coordinate derivatives in a product of continuous periodic
path spaces. The graph is closed by the one-dimensional fundamental
theorem on the lift. Thus `Z` is continuous at zero into `C^1`, and

```text
|h(t)−1|∞ = O(t^{1−κ}),     |∇h(t)|∞ = O(t^{1/2−κ}).
```

For positive-time joint smoothness use nested time strips away from zero.
Bounded forcing and the heat kernel give `C^{1+α}` in space for every
`0<α<1`. If the forcing is bounded in spatial `C^{m,α}`, cancellation
of Gaussian derivative kernels gives a gain up to (strictly less than)
two derivatives, with continuity into the lower target norm. Apply
this repeatedly to the smooth local nonlinearity and the smooth
coefficients `B,div B`, choosing decreasing Hölder exponents bounded
away from zero and nested strips around each positive time. Time
derivatives then follow from the equation and the generator identity,
in successively lower spatial norms. For an explicit proof of the
gain, interpolate the sup estimate on a kernel derivative with the
next derivative estimate to control spatial Hölder differences.
Subtract the forcing at the evaluation point for kernels of zero
integral. The resulting small-scale factors give integrable time
singularities on each strip. Choose the final comparison horizon
strictly inside the construction interval to have smoothness at its
upper endpoint.

By the matrix product rule,
`∂t U_i=Ad_h(∂t B_i)−D_{U,i}((∂t h)h⁻¹)`. Here and below
matrix logarithmic derivatives are identified with their unique Lie
algebra lifts via `ι`. Spatial covariance of curvature and `covD`,
from #43, gives `∂t U=−covDivCurvature(U)+D_U div U`. This is the
DeTurck equation with the nonlinearity in #43. The sign follows from
the source spacetime transformation, L2905–2948. The trace estimate
requires only bounded-function multiplication:

```text
|U(t)−B(t)|∞ ≤ C (|h(t)−1|∞ |B(t)|∞ + |∇h(t)|∞)
             ≤ C (t^{1−3κ/2} + t^{1/2−κ}).
```

Associate positive-time smooth functions to their distributions by
`IsRepresentedBy`. The mass-one heat bound gives
`‖u‖_{𝒞^{−κ}}≤‖u‖∞` for represented bounded smooth functions.
Together with the frozen trace of `B`, the last display gives the same
trace for `U`. At positive times smoothness and this norm bound
give continuity in the frozen negative norm. We also get
`sup_{t>0} t^{κ/2}‖U(t)‖∞<∞`.

## 3. Rough DeTurck well-posedness and comparison

The precise local theory used here is for the deterministic polynomial
`N(U)` of #43, on the period-`2π` torus, with data in the frozen
little `𝒞^{−κ}` space, `0<κ<1/2`. Its local solutions are continuous
into that space at zero, smooth at positive times, and controlled by

```text
‖U‖_{X_τ} = sup_{0<t≤τ} t^{κ/2}‖U(t)‖∞
          + sup_{0<t≤τ} t^{(1+κ)/2}‖∇U(t)‖∞.
```

For the usual existence argument use the heat evolution of the initial
distribution plus Duhamel in this complete weighted space of continuous
positive-time paths with continuous first spatial derivatives. The
linear term is bounded by `C‖A₀‖_{𝒞^{−κ}}`, using the frozen heat norm
and `∇H_{t/2}H_{t/2}`. Its trace in the same norm follows from
smooth density, heat boundedness in the norm and the approximate
identity for the smooth approximants. To bound its operator norm,
combine the semigroup law and sup norm contraction. For testing
scale `r≤1` and flow time `t` with `r+t>1`, write
`H_{r+t}=H_{r+t-1} H_1`. Prove the heat semigroup law
and this compatibility for `TestDual` via the flat kernel/Fourier
bridge in #43. For a ball of weighted radius `R`, the nonlinear
forcing is bounded by
`C_S (R² s^{−(1+2κ)/2}+R³ s^{−3κ/2})`. For every `p<1`,
`∫₀ᵗ (t-s)^{-1/2}s^{-p}ds = C_p t^{1/2-p}`. The value estimate uses
the same integral without the first factor. Both forcing exponents
are less than one. The nonlinear map gains
`τ^{(1−κ)/2}` for quadratic terms and `τ^{1−κ}` for cubic terms
in `X_τ`. Its value contribution tends to zero in the negative norm
as well, by the unweighted sup estimate. Apply contraction and the
positive-time bootstrap of §2. This is the elementary flat parabolic
specialization of the strategy in the pinned source L6367–6450.
See [Chandra–Chevyrev–Hairer–Shen, Eq. (1.5) and the heat-equation setup](https://numdam.org/articles/10.1007/s10240-022-00132-0/).

The gauge-transformed solutions constructed in §2 are initially
known only to satisfy the value half of the weighted norm. To place
any such classical `U` in `X_τ`, use Duhamel starting at `a=t/2`.
If `‖U(s)‖∞≤M s^{-κ/2}` set
`Y_t=sup_{a<s≤t}(s−a)^{1/2}‖∇U(s)‖∞`, finite by positive-time
smoothness. The gradient kernel estimate and the convolution of
`(s−a)^{-1/2}` with `(r−s)^{-1/2}` give

```text
Y_t ≤ C M t^{-κ/2} + C M t^{(1−κ)/2} Y_t + C M³ t^{1−3κ/2}.
```

Absorb the middle term for small `t`, then evaluate at the right
endpoint to bound `t^{(1+κ)/2}‖∇U(t)‖∞`. Larger times in the common
interval have the same type of bound by compactness.

For two classical flows in this class with the same trace, first
write the difference Duhamel equation starting at `ε>0`.
The initial term vanishes as `ε↓0`. For fixed `t>0` apply
`‖H_{t-ε} v‖∞ ≤ C_t‖v‖_{𝒞^{−κ}}` to their trace difference and
the semigroup gradient estimate for the differentiated equation.
The integrable forcing bound above justifies passing both integrals
to time zero. If both weighted norms are at most `R`, expanding
the polynomial difference gives

```text
‖N(U(s))−N(U'(s))‖∞ ≤ C_S ‖U−U'‖_{X_τ}
                        (R s^{−(1+2κ)/2}+R² s^{−3κ/2}).
```

The kernel estimates now give a factor
`C_{S,κ}(R τ^{(1−κ)/2}+R² τ^{1−κ})<1` after shrinking `τ`.
It follows that the two gauge transforms agree on `(0,τ]`.
The proof of the frozen uniqueness anchor only needs this comparison
and the gradient estimate, since the two classical solutions have
already been constructed from the given flows. The existence part of
the standalone rough DeTurck theory can be separated.

### The stated gauge regularity at time zero

The source uses `C_t^0 𝒞_x^{2−2κ}`, with the classical spatial norm
`C^{1,1−2κ}` equivalent at this noninteger exponent. Applying the endpoint heat estimate
to an `O(s^{-κ})` bound produces the kernel
`(t-s)^{-(1−κ)}s^{-κ}`, whose integral is bounded at zero with
no decay. To obtain continuity in the stated exponent, first carry
out §§2–3 in `C_t C_x^1`. Each transformed flow then has a Duhamel
formula from the trace by the same limiting argument, and satisfies
`t^{κ/2}‖U(t)‖∞→0`. The linear term has this property by smooth
density in the frozen little space and the nonlinear term by the
strictly positive powers in §3. The sup defect in §2 transfers it to
`B`. The divergence evolution then gives
`t^κ‖div B(t)‖∞→0`: split its backward integral at a fixed small
positive time, using the arbitrarily small weighted value bound for
`B` on the early part and the fixed bound for the weighted velocity.
Thus `F_B(Z(s))=o(s^{-κ})`, since all terms other than `div B`
are bounded or `O(s^{-κ/2})` in the fixed `C^1` gauge ball.
The absolute kernel derivative and spatial Hölder estimates yield
`‖H_r‖_{C^0→𝒞^{2−2κ}}≤C r^{-(1−κ)}` for `r≤1`.
The endpoint kernel multiplied by the vanishing weighted forcing
now gives convergence to zero in `𝒞^{2−2κ}`. Compose with the
smooth exponential map in this Hölder norm. Each spatial slice of
the gauge, including the identity trace, is smooth and thus belongs
to the little Hölder space. This recovers the source regularity after the
comparison class is established, independently of the comparison's
use of `C^1`.

## 4. Recover the original gauge and finish

The common DeTurck field has
`|div U(t)|∞≤C t^{−(1+κ)/2}`, integrable at zero since
`(1+κ)/2<1`. This justifies the last observation at L6617 and
the integral version of the matrix equation
`∂t h=−ι(div U) h`. For uniqueness of two existing gauges one can
differentiate `h⁻¹h'`. Its derivative is zero on the common interior,
and its trace is 1. Continuity extends the equality to the right
endpoint. The identical gauge transforms now imply equality of the
original fields by injectivity of conjugation and of `ι`.
Use `isYMFlowOn_Icc_unique` from #43 on `[r,T]` for
`0<r<τ`. `ContDiffOn` restricts from `(0,T]` to that closed
interval, and the interior of the smaller interval lies in the
interior of the larger one. Smooth uniqueness and local equality
cover `(0,T]`, including the endpoint `T`.

## 5. Potential reuse for the gauge-invariant norm

The proof at L6620–6632 reuses the approximate Coulomb bounds, the two
identity-trace gauge constructions, the DeTurck comparison in
`X_τ` and the time-component transformation. Its additional step
has initial gauge `h₀=g₁g₂⁻¹∈𝒢_{1−κ}`. For DeTurck fields the
gauge equation becomes
`(∂t h)h⁻¹=Ad_h div U₂ − div(h•U₂)`.
Expanding cancels `div U₂`, leaving quadratic first derivatives of
`h` and terms linear in both `∇h` and `U₂`. A weighted Picard
scheme starts from `H_t h₀` with sup value and
`t^{κ/2}‖∇h‖∞` bounds. This is the same temporal-component
calculation as [Chandra–Chevyrev–Hairer–Shen, Eq. (2.5) and §7.1](https://www.numdam.org/item/10.1007/s10240-022-00132-0.pdf).
The additional proof must preserve membership in `G` for a general rough trace,
obtain convergence in the little `C^{1−κ}` norm using actual
smooth group-valued approximants, and prove compatibility and
composition for the frozen distributional gauge actions. In
particular, prove that `h•U₂` has the weighted value estimate using
the bound on `∇h`, and that its frozen trace equals that of `U₁`
using the approximation and composition statements. These are
needed before using the gradient estimate and comparison in §3. Once
`h•U₂=U₁` is established, `h₁⁻¹ h h₂` has zero temporal
logarithmic derivative and equals `h₀` at all positive times.
Covariant heat propagation, norm equality and existence of an
initial-class representative are further downstream obligations.

## 6. Proposed helper boundaries

`Conn`, `divFlat` and `IsDeTurckOn` use the proposed meanings in
#43. `HasRoughTrace κ T A₀ U` is the existential
`IsContNegHolderOn`/representation conjunct of `IsYMFlowFrom`.
`HasWeightedC0` and `HasWeightedC1` mean a finite real constant
bounding each pointwise expression `t^(κ/2) * ‖U t x‖` and
`t^((1+κ)/2) * ‖torusPartial j (U t) x‖`, respectively.
`IsForwardGauge S T U g` requires `g 0 = fun _ => 1`,
pointwise time continuity of the gauge matrices on `Icc 0 T`, and
the matrix `HasDerivAt` equation
`∂t g = −S.ι(divFlat (U t) x) * g` at times in `Ioo 0 T`.
The proposition bodies below were checked in scratch against sealed
imports. The helper sizes are estimated Lean proof lines.

| Proposed helper | Proposed module under `YangMillsGlobal/YMFlow/` | Dependencies and scope | Lines |
| --- | --- | --- | --- |
| `curvatureNorms2d`, `divVelocityZero` | `Curvature2d` | Shared #43 algebra. Norm equalities for any smooth connection, and zero covariant divergence for flow velocity via `[D₀,D₁]`. | 100–240 |
| `approxCoulombBounds` | `ApproxCoulomb` | §1 weighted bounds for `T≤1`. Uses `Curvature2d` and scalar time integration. | 180–360 |
| `heatFlowTrace`, `heatHolderGain`, `interiorSmoothBootstrap` | `FlatHeat/Distribution`, `FlatHeat/Regularity` | Identify flat kernel on distributions and prove norm/trace properties and strip bootstrap in §§2–3. Uses the #43 kernel and Duhamel. | 600–1200 |
| `matrixExpLogDeriv`, `deTurckGaugeLocal` | `Gauge/ExpChart`, `Gauge/RoughLocal` | §2 logarithmic differential, small chart contraction, positive-time smoothness, transfer to `U` by #43 covariance. Uses `ApproxCoulomb` and FlatHeat. | 600–1100 |
| `deTurckWeightedGradient`, `deTurckRoughUnique` | `DeTurck/RoughComparison` | §3 shifted estimate, trace limiting argument and weakly singular contraction. Uses #43 equation and heat, plus `heatFlowTrace`. Reusable in §5. | 350–650 |
| `deTurckRoughLocal`, `deTurckGaugeEndpoint` | `DeTurck/RoughLocal`, `Gauge/RoughEndpoint` | Standalone DeTurck construction and exact source endpoint regularity. The latter uses the weighted mild estimate and `divVelocityZero`. | 250–550 |
| `forwardGaugeUnique`, `yangMillsInitialClassUnique` | `Gauge/MatrixODE`, then the named #44 provider | §4 ODE comparison and reconstruction, using `SmoothUniqueness` from #43. | 150–280 |

```lean
-- curvatureNorms2d
∀ (A : Conn 𝔤) (x : Torus2),
  twoFormNorm (curvature S A x) = ‖curvature S A x 0 1‖ ∧
  ‖covDivCurvature S A x‖ =
    ‖(WithLp.toLp 2 (fun j : Fin 2 =>
      covD S.bracket A j (fun y => curvature S A y 0 1) x) : OneFormVal 𝔤)‖

-- approxCoulombBounds
∀ (κ T : ℝ) (A₀ : TestDual (OneFormVal 𝔤)) (B : ℝ → Conn 𝔤),
  0 < κ → κ < 1 / 2 → T ≤ 1 → IsInitialClassFlow S κ T A₀ B →
    HasWeightedC0 κ T B ∧
      ∃ M : ℝ, ∀ t ∈ Set.Ioc 0 T, ∀ x, t ^ κ * ‖divFlat (B t) x‖ ≤ M

-- deTurckGaugeLocal (the core interface needed by the provider)
∀ (κ T : ℝ) (A₀ : TestDual (OneFormVal 𝔤)) (B : ℝ → Conn 𝔤),
  0 < κ → κ < 1 / 2 → IsInitialClassFlow S κ T A₀ B →
  ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∃ (U : ℝ → Conn 𝔤) (g : ℝ → Torus2 → S.G),
    IsDeTurckOn S (Set.Ioc 0 τ) U ∧ HasRoughTrace κ τ A₀ U ∧ HasWeightedC0 κ τ U ∧
    IsForwardGauge S τ U g ∧
    ∀ t ∈ Set.Ioc 0 τ, IsSmoothGaugeActionConn S (g t) (B t) (U t)

-- deTurckWeightedGradient
∀ (κ T : ℝ) (U : ℝ → Conn 𝔤),
  0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 → IsDeTurckOn S (Set.Ioc 0 T) U →
    HasWeightedC0 κ T U → HasWeightedC1 κ T U

-- deTurckRoughLocal
∀ (κ T : ℝ) (A₀ : TestDual (OneFormVal 𝔤)),
  0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 → A₀ ∈ negHolderSpace (-κ) →
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∃ U : ℝ → Conn 𝔤, IsDeTurckOn S (Set.Ioc 0 τ) U ∧
      HasRoughTrace κ τ A₀ U ∧ HasWeightedC0 κ τ U ∧ HasWeightedC1 κ τ U

-- deTurckRoughUnique
∀ (κ T : ℝ) (A₀ : TestDual (OneFormVal 𝔤)) (U U' : ℝ → Conn 𝔤),
  0 < κ → κ < 1 / 2 → 0 < T → T ≤ 1 → IsDeTurckOn S (Set.Ioc 0 T) U →
    IsDeTurckOn S (Set.Ioc 0 T) U' → HasRoughTrace κ T A₀ U → HasRoughTrace κ T A₀ U' →
    HasWeightedC0 κ T U → HasWeightedC0 κ T U' →
    HasWeightedC1 κ T U → HasWeightedC1 κ T U' →
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧ ∀ t ∈ Set.Ioc 0 τ, U t = U' t

-- forwardGaugeUnique
∀ (T : ℝ) (U : ℝ → Conn 𝔤) (g g' : ℝ → Torus2 → S.G),
  0 < T → IsForwardGauge S T U g → IsForwardGauge S T U g' →
    ∀ t ∈ Set.Icc 0 T, g t = g' t
```

## 7. Pinned APIs and open points

- The frozen `negHolderNorm` is an ENNReal supremum for `α<0` and
  finite-order distributions. `negHolderSpace` is its smooth closure.
  `IsContNegHolderOn` gives membership plus time convergence of the
  differences. `IsRepresentedBy` identifies a distribution by
  testing with the torus integral. Semigroup identities, norm
  inequalities on represented functions, and the heat trace
  estimates in §3 still need proofs. Use Haar mass `(2π)^2` in
  the normalization of represented distributions and account for
  the factor `(2π)⁻²` in the frozen Fourier series.
- `IsSmoothGaugeActionConn` supplies the exact matrix relation
  for §2, and `S.mem_range_ι` the exponential characterization.
  `IsHolderGauge` covers the little class `1/2<α<1`, with smooth
  G-valued approximants. The frozen `IsGaugeActionConn` and
  `IsGaugeActionHiggs` are relational limit definitions. The
  `IsHolderGauge` exponent range is appropriate for §5 and a
  separate regularity estimate on smooth lifts expresses
  `𝒞^{2−2κ}`.
- The relevant checked Mathlib APIs include
  `ContractingWith.exists_fixedPoint'`,
  `ContractingWith.fixedPoint_unique'`,
  `hasFDerivAt_integral_of_dominated_of_fderiv_le`,
  `UnitAddTorus.mFourierCoeff_eq_integral`,
  `UnitAddTorus.hasSum_mFourier_series_apply_of_summable`,
  `hasFDerivAt_tsum_of_isPreconnected`,
  `hasDerivAt_exp_smul_const`, `NormedSpace.exp_analytic`,
  `IsPicardLindelof.exists_eq_forall_mem_Icc_eq_picard` and
  `ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt`. The torus period
  and real coefficient bridge, weighted path spaces, Hölder
  smoothing, logarithmic derivative and Duhamel/trace estimates
  are project work. The ordinary integral Gronwall helper from
  #43 is optional for the matrix comparison.

The endpoint issue is in the proof sketch at L6613, rather than
the frozen definitions. The vanishing argument above supplies the
extra estimate. Before fixing Stage 2 statements, agree whether
to land the exact source endpoint regularity and the standalone
rough DeTurck existence in the same sequence of helper PRs. The
core uniqueness provider needs the smaller gauge interface shown
in §6. The shared smooth lemma belongs outside the root closure and
both quarantined providers until the lead orchestrator lands it.
