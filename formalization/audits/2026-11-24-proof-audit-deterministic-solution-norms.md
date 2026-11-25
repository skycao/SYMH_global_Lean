# Proof audit J36: §8.2 assembly `deterministic_components_solution_norms_internal` (#105)

The object is `LocalTheory/DeterministicSolutionNorms.lean` (365 lines, sha256 `3851afe4…2c75`).
One independent Claude Opus 5.5 agent, who did not write the file, audited it read-only. The
verdict is **PASS WITH NOTES**, and no proof fix was needed.

- **Statement.**
  - It is verbatim the S32-N text, which is the S32-M text of `local:prop-higgsdet-sdet`
    (L9360–9371) under an internal name.
  - Its type equals the S32-M theorem's type in both directions. The candidate is git-ignored at
    `formalization/candidates/Section8DeterministicComponents.lean.txt` and still awaits author
    approval.
  - The S32-N texts of N-L1 to N-L4 close with the landed inputs.
  - The proof uses only `propext`, `Classical.choice` and `Quot.sound`.
- **Form.** The forbidden-construct lint and the module check pass. The file declares no
  instances. Its import closure (450 modules) contains no draft anchor or provider.
- **HARD RULE 2.** The statement takes only the printed hypotheses, and every one is used.
- **Meaning.**
  - **Constants.** C₀, γ₀ and ϰ come first. T₀ and K₄ come from N-L4. K is fixed before T, the
    data, B and the kernels.
  - **Higgs bounds.** The ★ conjunct comes from N-L1★. The Higgs bound holds for every class-2κ
    propagation, via N-L1 and N-L2.
  - **F2 finiteness.** It is derived from `max A R ≤ T^{−1/γ₀}` before any `toReal`.
  - **Absorption.** The auditor re-derived it by hand. A single filter `0 ≤ 1−κ−3δ−2/γ₀`
    suffices. The Higgs terms are bounded by (4K₄²+20K₄³)(A+R), and the connection terms by
    (5K₄²+20K₄³)T^{−2δ}(A+R)², with Λ·T^{−2δ} ≤ T^{−3δ}. The audit found no junk routes.
- **Note.** The private ϰ filter repeats a pattern found in other private filters; a later cleanup
  could make it one public lemma.
