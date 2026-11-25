# Seal audit: `curved_kernel_terminal_gaussian_posSource_v1` (#101)

An independent Claude Opus 5.5 agent audited the seal read-only. It did not write the provider,
the internal proof or the seal edits. **Verdict: PASS WITH NOTES**, with nothing blocking.

Object: branch `work/101-kernel-wave2` on `main` `74a3988`. The anchor is
`YangMillsGlobal.curved_kernel_terminal_gaussian_posSource` (`eq:qB-ptwise-bounds`, TeX
L4350–4354 with the base-point shift L4333–4335; A-031, R-045).

## Checks

1. **Frozen file.** The diff changes only the proof region: `by sorry` became `by exact
   YangMillsGlobal.Proofs.Heat.curved_kernel_terminal_gaussian_posSource S act hLie hSkew`. The
   prefix and suffix hashes, recomputed as `check_frozen_anchors.py` does, equal the manifest's
   (`20ee5528…5cc4`, `169ad007…b164`). The guard prints `FROZEN-ANCHOR GUARD OK`.
2. **Manifest.** The only change is that anchor's `state`, from `DRAFT_SORRY` to `SEALED`. Its
   `implementation` names the provider module and the export used. The draft allowlist is empty.
3. **Provider.** Its statement text, from `variable` to `:=`, is identical to the frozen file's.
   - Its proof is the internal theorem
     `Proofs.curved_kernel_terminal_gaussian_posSource_internal S act hLie hSkew`.
   - The anchor, the provider and the internal theorem have syntactically equal types (`Expr`
     equality).
   - Only the frozen anchor imports the provider.
   - The closures of the internal module, the provider and the root contain no `DRAFT_SORRY`
     anchor or provider.
4. **Axioms.** The anchor, the provider and the internal theorem each depend only on `propext`,
   `Classical.choice` and `Quot.sound`.
5. **Root.** The root imports the sealed anchor and the internal module, in the local
   lexicographic order.
6. **Statement fidelity.**
   - **Quantifiers.** The quantifier order is `∀ᶠ C₀`, then `∃ c` before `∀ k`, then `∃ C` per
     `k` (D6). The constants are uniform in all data.
   - **Base-point shift.** The curvature norm and the Gronwall factor are taken on `[s, t]`, and
     the Gaussian is `(t−s)^{−(k+2)/2} exp(−c·dist(x,y)²/(t−s))`.
   - **Hypotheses.** They are only the Lie and skew properties of `act`, the flow on `Ioc 0 T`,
     the kernel predicate and the time ranges (HARD RULE 2).
   - **No vacuity.** The right-hand side is never `0·⊤`, because the Gronwall factor is ≥ 1 for
     `C₀ ≥ 0`. It is `⊤` only where the source bound is void. The kernel class is nonempty by the
     landed general-act existence theorem.
7. **Form.** The forbidden-construct lint and the module check pass.

## Notes

- The two in-place edits keep the text of their rewritten public theorems. Their consumers
  (`Heat/MixedDerivativeBounds`, `Heat/KernelSpaceTimeWords`, `Deterministic/RestartJetComparison`,
  `Deterministic/ConnectionTerminalWords`) are compiled by the full gate.
- `Heat/HigherBackwardKernelWords.lean` has 1468 lines, close to the 1500-line cap.
- The anchor requires `t − s ≤ 1`, not `t ≤ 1`. This is the faithful reading of the shift
  (`t₀ = t − s ∈ (0, 1]`).

The full gate (`scripts/check_all.sh`) on the combined branch is recorded in the landing PR.
