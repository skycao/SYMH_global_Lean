# Seal audit: Stream C freeze (A-012) — `Frozen/Renorm/`, `Frozen/Params/`, `Proofs/Renorm/`

Recorded by the Stream C orchestrator from the auditor's returned report. Date: 2026-11-17.
Auditor: independent Claude Opus 5.5 sub-agent, neither the author of the frozen modules (the
Stream C orchestrator) nor of the provider proofs (the pre-approval auditor). Read-only: nothing in
the repository was edited (the concurrent edits to `YangMillsGlobal.lean`, `frozen-anchors.json`,
`RULINGS.md`, `DEPGRAPH.md` are the orchestrator's). Probes in a fresh `mktemp -d` directory, deleted.
Lean run only as `nice -n 5 lake env lean <scratch file>`.

**Verdict: PASS WITH NOTES.** No BLOCKING or MAJOR finding. The freeze matches the approved draft 2;
the three seals (`inner_bil`, `bil_unique`, `casimir_basis_indep`) are well formed with correct
provider proofs; `mollifierClass_nonempty` is properly quarantined as `DRAFT_SORRY`. Notes are
cosmetic (redundant direct imports).

## Checks

1. **Fidelity of the freeze: PASS.** Candidate sha256 recomputed `de924ae6…38dd` (approved).
   Text reduction (script): 16 blocks (docstring + declaration); after mapping each frozen theorem's
   `:=` + marker region back to `:= by\n  sorry`, every frozen file matches exactly one candidate
   block byte for byte, and every candidate block is used. The shared `variable` block is
   byte-identical where present (Bil, InnerBil, BilUnique, CasimirGG/GV/VG, CasimirBasisIndep,
   RenormA, RenormPhi) and omitted where n, 𝔤, V are not mentioned (no effect). `open scoped
   TensorProduct` exactly in the three files using `⊗[ℝ]`/`⊗ₜ[ℝ]`. Nothing semantic added (grep for
   `open`, `attribute`, `set_option`, `instance`, `notation`, `local`, `scoped`, metaprogramming and
   `#` commands). Elaboration check: a namespaced copy of the candidate elaborated next to the frozen
   modules; full `pp.all` output (`#print` of the 12 definitions, `#check` of the 4 theorems)
   identical for all 16, modulo whitespace and auto-generated `_proof_N` names (renumbered by the
   split; proofs of propositions). So the reduced import lists change no elaborated term.
2. **Module form (HARD RULE 5): PASS.** `module` first (only a `--` comment before it); the 12
   definition files `@[expose] public section`, `public import` only; the 4 theorem files `public
   section`, five markers exactly once and in order (Gronwall / ExistsUniqueSmoothYMFlowFrom layout),
   provider imported by plain `import`; exactly one top-level, non-private declaration per file
   (guard's `declarations()`); all files ≤ 64 lines.
3. **Seal bodies: PASS.** `  by exact YangMillsGlobal.Proofs.inner_bil S u v h` (52 B),
   `  by exact YangMillsGlobal.Proofs.bil_unique S L hL` (52 B),
   `  by exact YangMillsGlobal.Proofs.casimir_basis_indep S u₁ u₂ v₁ v₂` (76 B); one line each, within
   the 1-line / 120-byte limit. The guard's own `check_theorem_region`, `explicit_binder_names`,
   `check_declaration` run on the four files (stub hashes): no errors besides stub-hash drift; binder
   names `[S,u,v,h]`, `[S,L,hL]`, `[S,u₁,u₂,v₁,v₂]`; the DRAFT body `  by sorry` matches the regex.
4. **Provider proofs: PASS.** No `sorry`/`admit`/forbidden construct in `Proofs/Renorm` or the
   frozen files except the registered DRAFT body. Statement identity: `example :
   @YangMillsGlobal.X = @YangMillsGlobal.Proofs.X := rfl` for all three; `pp.all` types textually
   identical (universes included). `#print axioms`: all 12 definitions, the three sealed theorems,
   the three provider theorems and the helper `casimirBasisIndep_sum_onb` use only
   `[propext, Classical.choice, Quot.sound]`; `mollifierClass_nonempty` additionally `sorryAx`.
   The helper is unconditional, distinctly named, not source-facing. `.olean` files newer than
   sources for all sampled modules.
5. **Quarantine and cycles: PASS.** `MollifierClassNonempty` / `mollifierClass_nonempty` occur only
   in the frozen anchor (which imports its provider) and the provider's docstring; the provider is
   empty and imports only `Frozen.Renorm.MollifierClass`; the root does not import the DRAFT anchor;
   R-019 rule 2 holds. `Proofs.BilUnique` importing the frozen SEALED `InnerBil` is allowed (plain,
   proof-only import of a SEALED export). No cycles or reverse imports:
   `Frozen.BilUnique → Proofs.BilUnique → Frozen.InnerBil → Proofs.InnerBil → Frozen.Bil`;
   `Frozen.CasimirBasisIndep → Proofs.CasimirBasisIndep → Frozen.CasimirGG/GV/VG`. The root imports
   all 14 SEALED Renorm/Params anchors (rule 1).
6. **Imports: PASS (NOTES).** `Bil.lean` keeps the candidate's full 9-line import list, identical in
   content and order (F8). Imports sufficient and meaning-preserving (terms identical).
   `Mathlib.Basic.Real.Basic` is correct (`Mathlib.Data.Real.Basic` is a `deprecated_module` since
   2026-08-27 re-exporting it).

## Findings

- **N1 (NOTE, imports).** Redundant direct imports already reached transitively: `RenormA` (`Dual`,
  `YMHSetting`, `Deriv.Basic`, `IntervalIntegral.Basic`), `RenormPhi` (`Deriv.Basic`,
  `IntervalIntegral.Basic`), `CasimirGV` (`Dual`, `YMHSetting`); `MollifierClass` imports
  `InnerProductSpace.Basic` (likely heavier than needed). Harmless; do not change (frozen hashes).
- **N2 (NOTE, seal ordering).** `bil_unique_v1` stays valid only while `inner_bil_v1` is SEALED
  (its provider imports the frozen `InnerBil`); the two anchors must never be handled separately.
- **N3 (NOTE, helper visibility).** `YangMillsGlobal.Proofs.casimirBasisIndep_sum_onb` is a public
  export of a provider; acceptable (unconditional, general). If needed later, move it to an
  `Analysis/` library module rather than importing the provider.
- **N4 (NOTE, robustness).** `Proofs.InnerBil` closes with `simp [bil]` (default simp set): fine for
  the pinned toolchain; relevant for future Mathlib bumps.

## Probes (deleted)

`reduce.py` (text reduction, 16/16); `Probe.lean` (three `rfl` statement identities, `pp.all`
comparison 3/3, `#print axioms` for 20 constants); `Cand2.lean` (namespaced candidate copy, `pp.all`
of all 16 declarations next to the frozen ones, 16/16 identical modulo `_proof_N` names);
`guardsim.py` (the guard's own region/binder/declaration/header checks on the new files); greps for
forbidden constructs, extra commands, quarantine tokens and import edges; `diff` of Bil's import
list; `.olean` vs source timestamps.
