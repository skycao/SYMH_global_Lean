# A-011 gauge-invariant norm seal audit

Independent Claude Opus source audit `bebcca22-362e-4b60-a724-ba7a8305a27d` passed with no blocking findings. The statement is the existing A-011 declaration for existence and equality of time-one witnesses. R-024 (2)–(4) fixes the horizon and permits the equality conclusion. The approval and the original declaration are recorded on [PR #32](https://github.com/skycao/SYMH_global_Lean/pull/32#issuecomment-6963660792). The pinned manuscript SHA-256 is `ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c`. [Lemma](https://github.com/skycao/SYMH_global_Lean/blob/54eeb35/Yang-Mills_Global.tex#L6622-L6640) · [Time-one remark](https://github.com/skycao/SYMH_global_Lean/blob/54eeb35/Yang-Mills_Global.tex#L1662-L1676) · [Norm formula](https://github.com/skycao/SYMH_global_Lean/blob/54eeb35/Yang-Mills_Global.tex#L1928-L1933)

## Binders and carrier

| Binder | Bin | Evidence |
| --- | --- | --- |
| `n` | TYPING | Setting 1.1, dimension of the orthogonal matrix group |
| `𝔤` | TYPING | Setting 1.1 (ii), Lie-algebra carrier |
| `V` | TYPING | Setting 1.1 (iii), Higgs carrier |
| `NormedAddCommGroup 𝔤` | TYPING | Setting 1.1 (ii), normed Lie-algebra carrier |
| `InnerProductSpace ℝ 𝔤` | TYPING | Setting 1.1 (ii), real inner product |
| `FiniteDimensional ℝ 𝔤` | TYPING | Setting 1.1 (ii), matrix Lie algebra |
| `NormedAddCommGroup V` | TYPING | Setting 1.1 (iii), normed Higgs carrier |
| `InnerProductSpace ℝ V` | TYPING | Setting 1.1 (iii), orthogonal representation |
| `FiniteDimensional ℝ V` | TYPING | Setting 1.1 (iii), finite-dimensional representation |
| `S` | STANDING | Frozen `YMHSetting` (A-003) |
| `κ` | TYPING | Real exponent in L1929 and L6623 |
| `hκ` | RULED | R-024 (5), strict positivity |
| `hκ'` | RULED | R-024 (5), strict upper limit 1/2 |
| `A₀` | TYPING | A-004, distribution of one-form values |
| `Φ₀` | TYPING | A-004, distribution of Higgs values |
| `hA₀` | SOURCE | L6623, membership in the little negative Hölder space |
| `hΦ₀` | SOURCE | L6623, membership in the little negative Hölder space |

The premise counts are SOURCE 2, STANDING 1, TYPING 12, RULED 2, and EXCESS 0. Each quantified witness uses the same previously audited carriers and definitions.

| Existential output or universal argument | Bin | Evidence |
| --- | --- | --- |
| `∃ g`, `∀ g`, `∀ g'` | SOURCE | L6623, gauges in the little Hölder class |
| `∃ A`, `∀ A`, `∀ A'` | RULED | R-024 (2), the acted connection datum is an explicit value |
| `∃ Φ`, `∀ Φ`, `∀ Φ'` | RULED | R-024 (2), the acted Higgs datum is an explicit value |
| `∃ B`, `∀ B`, `∀ B'` | SOURCE | L1929 and L6623, Yang–Mills connections on the time-one slab |
| `∃ Ψ`, `∀ Ψ`, `∀ Ψ'` | SOURCE | L1929 and L6623, scalar covariant heat propagation |

The two universal witness assumptions and the existential witness output expand as follows.

| Witness clause | Bin | Evidence |
| --- | --- | --- |
| `IsGaugeActionConn S κ g A₀ A` | SOURCE | L1068–1075, L6623 |
| `IsGaugeActionHiggs S κ g Φ₀ Φ` | SOURCE | L1068–1075, L6623 |
| `InitialClass S κ 1 A Φ` | RULED | L1650–1658, R-024 (2), (4) |
| `IsInitialClassFlow S κ 1 A B` | RULED | L1652–1655, R-024 (2) |
| `IsCovHeatPropagation ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) κ 1 B Φ Ψ` | SOURCE | L1929, L6236–6240 and R-021 |

The equality ranges over all witnesses and uses the weighted supremum on `Ioc 0 1`. The represented negative Hölder paths on `Icc 0 1` supply the prescribed traces at zero. Both norm values are in `ℝ≥0∞`. The independent audit found EXCESS 0 in the witness clauses and in the equality statement.

## Proof and verification

The time-one background construction and scalar heat propagation supply the first witness and its finite covariant Hölder norm. The relative gauge respects both rough actions by common smooth approximations. The forward gauge equations identify the smooth relative gauge with `g' * g⁻¹`, and smooth uniqueness extends its connection identity to time one. A constant smooth gauge sequence transports the scalar heat trace. Covariant heat uniqueness identifies the transported Higgs flow, and invariance of the three terms in the supremum gives the equality. The heat-kernel gradient estimate supplies the scalar finiteness step.

The frozen file changes only inside the proof markers. Its approved prefix and suffix and all 41 definition-closure hashes pass the frozen-anchor guard. The reviewed source graph check passed with the new manifest digest. The root build and importing probes checked the frozen export, the registered provider, and the Higgs transport lemma. Each uses only `propext`, `Classical.choice`, and `Quot.sound`. The recomputed ABI is `1997694e4812d8816bb217bc954a90ad6ec0532a41b38a46dee0326ed8bded6c`, matching the approved manifest. The combined landing gate covers the final submitted tree.

| File | SHA-256 |
| --- | --- |
| `Frozen/InvNorm/GaugeInvNormWellDefined.lean` | `3e194ea6a4e68322fdca644bafc291cb1a1894e3ad63e919a4585b2e34238a59` |
| `Proofs/InvNorm/GaugeInvNormWellDefined.lean` | `07b17c62c1c72e6b842db16f45ef4eb350bfcaab25f7444079238a56018e9167` |
| `frozen-anchors.json` | `140a05a23dfa3a06c3f45f5e2209f10b8d4cfc605ea64b743c035729322b4e59` |

The audit noted that the witness has both an unnamed flow inside `InitialClass` and a named flow in `IsInitialClassFlow`. The proof uses the named flow and the data memberships of `InitialClass`, as the approved predicate allows.
