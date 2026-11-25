# #101 kernel estimates: freeze and seal

This freeze adds six theorem anchors under `Frozen/Heat/` for #101 (A-031, R-045):

| Anchor | Source | State |
|---|---|---|
| `curvature_norm_factorial_v1` | L4447–4452 | SEALED |
| `scalar_kernel_domination_posSource_v1` | L4339–4342 | SEALED |
| `scalar_kernel_terminal_gaussian_posSource_v1` | L4343–4346 | SEALED |
| `curved_kernel_terminal_gaussian_posSource_v1` | L4350–4354 | `DRAFT_SORRY` |
| `curved_kernel_difference_gaussian_posSource_v1` | L4355–4359 | `DRAFT_SORRY` |
| `mixed_spatial_kernel_gaussians_posSource_v1` | L4734–4743 | `DRAFT_SORRY` |

An independent freeze and seal audit of commit `c003084` passed every item.

- **Exact text.** The candidate SHA-256 matches the approval. All six frozen declarations, and the
  statements of the three sealed providers, are identical to the candidate from `theorem` to the
  final `:=`. The `open` lines, the `variable` block and the imports match. Each candidate
  docstring is the module docstring, plus the approval line.
- **Types and axioms.** Each sealed anchor is `rfl`-equal to its provider export, and the two types
  are syntactically equal. The three sealed anchors use only `propext`, `Classical.choice` and
  `Quot.sound`. The three drafts add only `sorryAx`, from their registered body. No binder type
  contains a `sorry`.
- **Manifest.**
  - The diff only appends: the old 232 anchors are a prefix of the new 238.
  - Every source range contains its label and display.
  - `abi_hash.py` reproduces all six hashes, and the frozen-anchor guard passes.
- **Imports.**
  - The root imports exactly the three sealed anchors.
  - Each provider is imported only by its own anchor, and nothing imports a draft anchor.
  - The empty providers import only a definition anchor.
- **Records.** The DEPGRAPH manifest hash matches. A-031, R-045 and the PROGRESS rows agree with the
  manifest and with the author's comments on #101.
- **Sealed proofs.**
  - `curvature_norm_factorial` is the landed `exists_curvNorm_curvature_le_factorial`.
  - The scalar domination uses `Proofs.norm_isCovHeatKernel_le_torusHeatKernel_of_skew`. Its slice
    regularity is discharged from the flow.
  - The terminal Gaussian uses
    `exists_ofReal_norm_covariantDerivativeKernelWord_isCovHeatKernel_le_curvNorm_gaussian` with
    c = 1/16, and a private bridge proved by structural recursion on words.
  - The lint and the module checks pass.

Notes. The kernel replay is left to the landing gate. Two provider docstrings cite TeX ranges wider
than the manifest ranges; both still contain their labels.
