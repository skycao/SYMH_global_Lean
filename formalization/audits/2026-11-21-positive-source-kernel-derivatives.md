# Positive-source scalar terminal derivatives and curvature correction

2026-11-21. Issue #101. Pinned source `Yang-Mills_Global.tex` at `54eeb35`.

| Implementation | SHA-256 | Independent source review |
| --- | --- | --- |
| `Heat/IteratedCovariantKernelGradients.lean` | `3dd47109924b1861784cb8b4ed6877f1774ce55999808e546f7a0cf34210d5ed` | Claude Opus `3526a218-67ee-4dae-b741-b813772e5764`, PASS |
| `Heat/IteratedCovariantKernelComparison.lean` | `7b9cff811754cb2941b6e96e1c36de30fac37b6177904fe8098f411c61dc7aa9` | Claude Opus `e4a86199-b980-47d0-b138-b887680e086d`, PASS |
| `Heat/KernelCurvatureDifference.lean` | `aba7897e20cd687729ec2fa0b245550f5c4f3a95557b1b2b93c067d9fa9831aa` | Claude Opus `f7a2d69c-e2e9-4732-a066-3be5810127d1`, scoped PASS |

The ordered terminal covariant derivatives satisfy the commuted scalar heat equation on the positive domain. The weighted energy combines all derivative words up to order $k$ and uses curvature on the source-to-terminal window. For $0<s<t\le T$ and $t-s\le1$, the operator bound in `exists_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_gaussian` has the factor $C_k(1+N^k)$ and the Gaussian $\exp[-d(x,y)^2/(16(t-s))]/(\sqrt{t-s})^{k+2}$. Here $N$ is the action-weighted source-relative curvature control defined in the comparison module.

For the $k=0$ curvature correction (TeX L4348–4357, L4486 onward), the signed identity has the order `diag p ∘ V ∘ q` with $V=2\operatorname{curvAct}(F_B)$. The actual kernels are consumed through their frozen fundamental-solution predicates. The endpoint argument separates the operators by smooth approximate-identity tests. The bound is $I e^I K_{t-s}(x-y)$ with $I=\int_s^t\sup_z\|V(r,z)\|\,dr$. The five imports questioned in the scratch review are all tracked on the landing base.

The focused Lean builds of `IteratedCovariantKernelComparison` and `KernelCurvatureDifference` passed. Exact importing probes checked 45 exports and used only `propext`, `Classical.choice`, and `Quot.sound`. The two displayed source-facing estimates consume the frozen predicates and no assumed Gaussian estimate or Duhamel identity.

Source-time-zero extension, positive-order curvature-correction estimates and the remaining mixed directions stay open.
