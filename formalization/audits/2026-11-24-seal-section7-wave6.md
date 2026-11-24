# Seal audit for the §7 linear-evolution and solution-norm estimates

The provider review is bound to Bjoern Bringmann's submitted head
`616d2238f8f7128f02d8d23ae96c6bf8599fe914`. The four registered provider
exports have the exact statements approved in A-019 and A-020.
[Provider PR](https://github.com/skycao/SYMH_global_Lean/pull/433)

- `linear_evolution_sol_one_v1` and `linear_evolution_sol_two_v1` use the
  approved rough-data class (2κ) under Assumption B. The positive-time
  data estimates give the respective integrable-data and covariant Hölder
  losses. The cutoff and word estimates transfer them to the exact dyadic
  block and horizon. The positive-time kernel estimates cover the dyadic
  base time and the terminal endpoint.
- `solution_spaces_hoelder_v1` uses the spatial supremum, the bound on its
  time derivative, and Hölder interpolation word by word. Its support
  hypothesis covers the closed left endpoint, including `η = 0`.
- `sol_different_regularities_weights_v1` uses the support of the block to
  compare weights and the dyadic floor to obtain the stated power of (T).
- The assembly proofs retain the approved hypotheses. Their frozen
  docstrings refer to the assembly's earlier planned file. The registered
  providers perform the assembly directly.

Independent Claude Opus reviews passed for the two linear-evolution
proofs (`603be4be-757b-41cb-92e9-7b371cdcb4bb`), the two norm assemblies
(`0d00c0cd-a6e6-4fb2-b7d8-e4eac8c7eada`), and the trichotomy groundwork
(`3147b182-9d89-4054-b116-3ee499c40572`). The shortened-horizon lemma
supplies the dyadic floors needed for F-8c. The trichotomy proof still
has to transfer the loss bound, kernel, and block norms to that horizon.

The candidate changes the four proof regions, manifest states, and root
imports. The manifest retains the approved statement ABI and text
hashes. The landing gate checks the exact types, the provider and wrapper
axioms, and replays the kernel on the root closure with these exports.
