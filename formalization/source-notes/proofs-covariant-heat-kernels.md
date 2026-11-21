# Positive-time covariant heat kernels

The A-008 anchors `existsUnique_isCovHeatKernel_v1` and
`existsUnique_isCovHeatKernelCurv_v1` use `IsFundamentalSolOn` on the domain
$0<s<t\le T$. The source is `kernel:def-kernels` at
L1453–1465 of the pinned paper. The two uniqueness lemmas are the scope of
[#73](https://github.com/skycao/SYMH_global_Lean/issues/73). Kernel existence
requires the same generic positive-time construction on two different
finite-dimensional real inner-product spaces.

## Smooth Cauchy problem on a slab

Construct the generic evolution on any compact slab $[a,b]$ with $a<b$.
For the given Yang–Mills background use a positive-time slab inside $(0,T]$.
The operator is $L(t)=\Delta+\sum_j b_j(t)\partial_j+c(t)$.
The coefficients are smooth through the covering map on the slab.

- From the covariant Laplacian, $b_j=2\operatorname{act}(B_j)$ and
  $c=\sum_j[\operatorname{act}(\partial_j B_j)+\operatorname{act}(B_j)^2]$.
  The curvature operator on one-forms has those componentwise terms and
  the zeroth-order term $2\operatorname{curvAct}$. Both sets of
  coefficients are derived from the frozen background and action.
- Write the first-order terms as $\partial_j(b_j u)-(\partial_j b_j)u$.
  Use the flat-heat contraction and one-derivative gain from
  [#90](https://github.com/skycao/SYMH_global_Lean/issues/90) to solve the
  Volterra equation. An exponential time weight controls the kernel
  $1+\tau^{-1/2}$ uniformly over the starting time in the slab. Agreement
  of the fixed points in overlapping function spaces gives propagation of
  every spatial order. The same estimates, with the positive-time
  $(t-s)^{1/2}$ derivative weight, give one-order smoothing and can be
  iterated at intermediate times.
- The integrated equation in each spatial $C^k$ space gives all within
  derivatives in time for smooth data. Evaluation and currying in the
  periodic $C^k$ spaces give joint `ContDiffOn` at both slab faces.
  The equation uses an ambient derivative at interior times. Classical
  uniqueness and the mild formula give evolution composition and
  agreement of solutions on overlapping slabs.
- The generic reversed adjoint has
  $\widetilde b_j(\sigma)=-b_j(-\sigma)^*$ and
  $\widetilde c(\sigma)=c(-\sigma)^*-\sum_j(\partial_j b_j(-\sigma))^*$.
  Periodic integration by parts yields the adjoint identity. Applying the
  generic evolution to these coefficients and differentiating the
  forward/backward pairing yields duality. The construction takes the
  reversed coefficients as a smooth parabolic operator.

The flat heat kernel uses mass one for unnormalized torus volume
$(2\pi)^2$. [#72](https://github.com/skycao/SYMH_global_Lean/issues/72)
starts with the one-circle factor. The two-dimensional follow-up needs the
product kernel, its symmetry and small-time supremum bounds for the kernel
and its first derivative, as well as the $L^1$ derivative bounds. The
periodic $C^k$ interfaces should allow Banach-valued functions for the
kernel currying argument.

## A smooth kernel from the evolution

1. Duality and backward $C^0$ boundedness yield forward $L^1$ boundedness
   on smooth data. Test a vector field against its smooth regularized unit
   vector and let the regularization tend to zero.
2. Split divergence-form Duhamel at the midpoint. On the first half use
   the flat kernel supremum and $L^1$ boundedness. On the second half use
   the one-derivative bound from $C^0$ to $C^0$ for the differentiated
   convolution. A weakly singular Gronwall estimate for
   $(t-s)\|u(t)\|_\infty$ yields the $L^1$-to-$C^0$ estimate.
3. Smooth the evolution on both sides using the flat heat semigroup.
   For a fixed positive gap, split the evolution at a middle time. The
   forward smoothing estimate controls output spatial derivatives.
   Duality moves the input derivatives of an approximate delta to the
   backward evolution, where the same smoothing estimate applies.
   Approximate-identity bounds then give a Cauchy estimate in every joint
   spatial $C^k$ norm, uniform on each slab with the gap bounded below.
4. Represent the evolution with the limiting kernel. Pass from the
   mollified operators using uniform convergence and the flat
   approximate identity. Smooth data determine the continuous integral
   kernel. This also gives the kernel composition identity and makes
   the construction independent of the slab.
5. To prove joint smoothness in all variables, select fixed intermediate
   times locally with $s<m_1<m_2<t$. Use the adjoint smooth-data
   evolution at the input end and the forward smooth-data evolution at
   the output end. Use regularity into the space of continuous kernels
   on the intermediate torus to apply the continuous bilinear
   composition integral. The output-time derivative at $T$ uses
   within derivatives. The initial-data face $t=s$ is handled by the
   smooth Cauchy problem in the first section.

The independent Opus plan identifies the $L^1$-to-$C^0$ estimate,
Banach-valued periodic $C^k$ evaluation, and operator-valued endpoint
regularity as the substantial steps before kernel assembly. Its Mathlib
API names still need to be checked when issuing the corresponding briefs.

[Pinned §2.1](https://github.com/skycao/SYMH_global_Lean/blob/54eeb35/Yang-Mills_Global.tex#L1440-L1465)
· [R-021](https://github.com/skycao/SYMH_global_Lean/blob/25236b52947f2709586fb7327aab8d3eccbe8979/formalization/RULINGS.md#L29)
· [Reviewed source map](https://github.com/skycao/SYMH_global_Lean/issues/61)
