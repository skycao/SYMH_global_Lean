# 2026-11-23 restart, covariance, and Mehler landings

The independent reviews checked internal proof statements against the pinned
manuscript. The landing queue reran the focused builds and importing axiom probes,
compared the replay snapshots with the project build outputs, and verified the
landed trees against the checked trees.

## PR #344

- #341 applied the product rule to the actual curvature kernel in the localized
  ray-transport frame on the cutoff plateau (L5579–5590). The orthogonality and
  reconstruction premises come from the existing transport identities.
- #342 compared the squared torus heat kernel with the plane variance and isolated
  the finite flat subtraction defect (L11054–11073 and L11142–11162).
- #343 supplied jointly measurable representatives for the prescribed smooth
  random curvature fields used in the global restart and local solution inputs.

The submitted head was `6f3793b98b0fef0d73c7740f964337f756b3b934` and the checked
base was `83ffe45a1ad5f42fbd52ed102200bfd890419643`. The merged commit
`3c810cb2b594a2b1dbd2287d5a6b996e8a4b9088` has the checked tree
`dacc3741f4984a94d99d0ced76846b1e50f7f2f3`. The gate printed
`CHECK-ALL OK` and `KERNEL-REPLAY OK`, with 383 modules in the root import
closure and 173 additional replay runs.
[Exact gate report](https://github.com/skycao/SYMH_global_Lean/pull/344#issuecomment-7104782903)

## PR #348

- #345 proved the conditional early-endpoint probability bound with the
  `(T / m) ^ p` factor under a common inverse-step moment bound (L15561–15582).
- #346 proved the flat counterterm limit in finite-time \(L^p\), independent of
  the mollifier. The actual covariant-to-flat comparison is tracked by #106.
- #347 proved the plane and torus derivative transfer and the three signed
  cutoff terms for the remainder of a forced profile (L5705–5723). It supplies
  the calculus needed to insert the ray-conjugated curvature kernel.

The submitted head was `646fa46a9f88a82536532abd50c3e17dc13b2c22` and the checked
base was `3c810cb2b594a2b1dbd2287d5a6b996e8a4b9088`. The merged commit
`9a6a264ab73089960957875bd23539497bf72098` has the checked tree
`2c951fac5f01b7d8cf3d66fbe0387385508c1a9b`. The gate printed
`CHECK-ALL OK` and `KERNEL-REPLAY OK`, with 383 modules in the root import
closure and 175 additional replay runs.
[Exact gate report](https://github.com/skycao/SYMH_global_Lean/pull/348#issuecomment-7105561975)

## PR #354

- #349 supplied the closed-source nonzero-datum Duhamel formula and general
  horizon versions on a singular-start slab. The weighted curvature norms
  supply the incoming integrability premise for the jump moments.
- #350 and #351 derived the pre- and post-jump curl split, the pointwise
  kernel identity, and its passage to the window fields on a common
  full-measure event. Both components use the same cylindrical Wiener process.
- #352 supplied limits and countable series in the frozen local solution
  norms. The one-sided derivative at the terminal time uses the mean value
  argument on `Ioc`, and the background's compact time slices give the
  spatial boundedness premise.

The submitted head was `f9752e70ebfff8599b688d5017442cdcea4a79cf` and the checked
base was `9a6a264ab73089960957875bd23539497bf72098`. The merged commit
`a2d2f033ecd72df2751f08454b790927c2383285` has the checked tree
`ca763022e1e0630b2fd1759e421dc5684ca31201`. All 95 importing export checks and
the full gate passed. Kernel replay covered 383 root-closure modules and 179
additional runs.
[Exact gate report](https://github.com/skycao/SYMH_global_Lean/pull/354#issuecomment-7106361440)
