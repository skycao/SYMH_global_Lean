# Seal audit of the smooth Yang–Mills time-scale theorems

The independent Claude Opus audit `68d31310-4444-485d-a220-01694dd35a14` returned **PASS WITH NOTES** for both seals. It reviewed the frozen exports in `d82bad18db62fbf67b64add1621d274b7fed93d4` on base `f79590a7b9621906b8fe4904e793ced7a5ccfd17`. This record summarizes the audit and the orchestrator's mechanical checks. The proofs landed in [PR #113](https://github.com/skycao/SYMH_global_Lean/pull/113) and the seals are in [PR #114](https://github.com/skycao/SYMH_global_Lean/pull/114).

The two proof bodies are bound to manifest digest `151a9a8d2c8f24c9b7e90d44cd35ef1a60bafdc5b3e1c97985a8290ccfb0555a` and the author-approved statements in A-015. The audit compared the exact public exports to the TeX at git `54eeb35`, L1965–1998 and L13363–13373, and to R-023 and R-030. The original approval is recorded in [PR #46](https://github.com/skycao/SYMH_global_Lean/pull/46).

## `timeScale2_eq_v1`

| Binder | Classification | Evidence |
|---|---|---|
| `n` | STANDING | Setting 1.1, R-012, ambient matrix dimension |
| `𝔤` | STANDING | Setting 1.1, Lie algebra carrier |
| `V` | STANDING | Setting 1.1, Higgs carrier |
| `NormedAddCommGroup 𝔤` | TYPING | A-003 |
| `InnerProductSpace ℝ 𝔤` | TYPING | A-003 |
| `FiniteDimensional ℝ 𝔤` | TYPING | A-003 |
| `NormedAddCommGroup V` | TYPING | A-003 |
| `InnerProductSpace ℝ V` | TYPING | A-003 |
| `FiniteDimensional ℝ V` | TYPING | A-003 |
| `S` | STANDING | A-003, frozen setting |
| `ε₀` | SOURCE | L1987, with arbitrary real value in the approved identity |
| `A` | SOURCE | L1987, initial connection |
| `B` | RULED | R-030 (7), arbitrary candidate witness |
| `hB` | RULED | R-030 (7), R-023 (2)–(3), a smooth YM flow from A as in L1997 and A-010 |

Counts are SOURCE 2, STANDING 4, TYPING 6, RULED 2 and EXCESS 0. The witness predicate entails smoothness on the nonnegative time slab, the flow equation in its interior and agreement with the initial connection at zero. The provider restricts any two witnesses to `Icc 0 t`, invokes the proved compact-interval uniqueness from #48, and identifies both dissipation integrands on that interval. The two inequalities for the infimum then use the given witness and the comparison with every admissible witness. The exact call in the frozen proof region is `by exact YangMillsGlobal.Proofs.timeScale2_eq S ε₀ hB`.

The test in the infimum is literally the one in the frozen `timeScale2` definition, including the factor of two, `Icc 0 t`, and `volume` on the torus of mass `(2 * Real.pi)^2`. The `ofReal` conversion preserves the comparison to the nonnegative dissipation, regardless of the sign of the real threshold. The audit's example that all `t ≥ 1` are admissible should be read with `ε₀ ≥ 0`. The approved witness-independence identity holds for any real `ε₀` because the threshold is identical on both sides.

## `timeScale_pos_v1`

| Binder | Classification | Evidence |
|---|---|---|
| `n` | STANDING | Setting 1.1, R-012 |
| `𝔤` | STANDING | Setting 1.1 |
| `V` | STANDING | Setting 1.1 |
| `NormedAddCommGroup 𝔤` | TYPING | A-003 |
| `InnerProductSpace ℝ 𝔤` | TYPING | A-003 |
| `FiniteDimensional ℝ 𝔤` | TYPING | A-003 |
| `NormedAddCommGroup V` | TYPING | A-003 |
| `InnerProductSpace ℝ V` | TYPING | A-003 |
| `FiniteDimensional ℝ V` | TYPING | A-003 |
| `S` | STANDING | A-003 |
| `ε₀` | SOURCE | L1987 |
| `δ` | SOURCE | L1987, R-027 (9) |
| `r` | SOURCE | L1969, carried as an arbitrary real in the approved claim |
| `γ₀` | SOURCE | L1997, carried as an arbitrary real in the approved claim |
| `hε₀` | SOURCE | L1987, strict positivity |
| `hδ` | SOURCE | L1987, strict positivity |
| `A` | SOURCE | L1987, smooth connection |
| `hA` | SOURCE | L1987, smoothness of the lift as in R-013 and A-010 |

Counts are SOURCE 8, STANDING 4, TYPING 6, RULED 0 and EXCESS 0. Two ruled conventions specify the conclusion. R-023 (1) uses the zero Higgs field in the horizon as in L13367 and L13371. R-030 (8) requires strict positivity.

Smoothness implies finite initial curvature energy. The zero-curvature and zero-Higgs terms use the `⊤` convention, and the other entries in the first minimum are positive. The energy identity bounds every flow witness's dissipation by the same initial energy `C` and gives the lower bound `min (1 / 2) (ε₀ / (2 * (C + 1)))` for the second scale. This holds for an empty witness set since the infimum then has value `⊤`. All helper premises are discharged inside the proof. The exact call in the frozen proof region is `by exact YangMillsGlobal.Proofs.timeScale_pos S r γ₀ hε₀ hδ hA`.

## Mechanical evidence and notes

The byte diff changes just the two registered proof bodies. The manifest retains the pinned ABI hashes and approval references, and both public theorem types were checked from `import YangMillsGlobal`. For each public export, `#print axioms` reported `propext`, `Classical.choice` and `Quot.sound`. The full landing gate result is recorded on the exact final head in PR #114.

The approved docstrings describe the earlier proof plan. The witness-independence proof uses #48 compact-interval uniqueness. The positivity proof uses a uniform energy bound across all witnesses. Neither route requires a new author decision. The independent auditor inspected source and proof routing, and the orchestrator ran the mechanical checks.
