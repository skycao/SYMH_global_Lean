# Independent pre-approval audit: Stream E, noise approximations and SYMH-ε (`StreamE.lean.txt`)

Recorded by the Stream E orchestrator (the lead orchestrator) from the auditor's returned report;
the substance is unchanged below this note. Date: 2026-11-18. Auditor: independent Claude Opus 5.5
sub-agent, not the candidate author. Read-only: nothing in the repository was edited or staged
(`git status` clean). Scratch directory from `mktemp -d`; probes deleted with the directory. Lean
run only as `nice -n 5 lake env lean <scratch file>`, one process at a time.

Candidate: `formalization/candidates/StreamE.lean.txt` (UNAPPROVED), draft 1, sha256
`1b580c34e49ea88c7bf113c22b378dcbebf31148fb5047d3156aac0f736951b6` (recomputed, matches; 156 lines).
Source: `Yang-Mills_Global.tex` sha256
`ab21a814b667c66785da8e514a00086d4a6007a8ae492fdd0ccb8d0892e96b7c` (recomputed, matches the pin).
Rulings read: R-008, R-014, R-015, R-018, R-021, R-022, R-024, R-027, R-028 (GitHub trace PR #38
comment 6983902637, read with `gh api`; it agrees with `RULINGS.md` and
`source-notes/stream-e.md` §3 and the author answers). Source read: L1048–1112, L1440–1468,
L1640–1720, L2596–2636, L4730–4745, L6318–6340, L7665–7710, L1936–1956, L2226–2250. Frozen
files read: all of `Setting/`, `Heat/` (`IsCovHeatKernel`, `IsCovHeatKernelCurv`,
`IsFundamentalSolOn`, `IsClassicalSolOn`, `CovLap*`, `CurvAct`), `Analysis/` (`TestDual`,
`TestFunctions`, `IsRepresentedBy`, `IsContNegHolderOn`, `NegHolderNorm`,
`TendstoNegHolderUniformlyOn`), `Noise/*`, `Initial/` (`IsYMFlowFrom`, `IsInitialClassFlow`,
`InitialClass`, `IsInitialClassFlowUnique`), `Renorm/` (`Bil`, `RhoEps`, `MollifierClass`,
`RenormA`, `RenormPhi`, `CRho`). Final probe file (candidate + extra imports + probes): exit 0,
0 errors, exactly one `sorry` warning (the candidate theorem).

**Verdict: PASS WITH NOTES. No BLOCKING finding.** All 10 declarations are faithful to the source
and R-028. The `rfl` bracket checks and the coordinate-form sign checks pass. The concrete-value
probes and the pairing characterization were proved with no `sorry`. The theorem has EXCESS 0 and
is judged plausibly TRUE, but its proof is a genuine research-level obligation.

```text
DECLARATION_FIDELITY: PASS (all 10 declarations)
DRAFT_ALLOWLIST: PASS (exactly one `sorry`: the body of `isSYMHEpsSol_unique`, candidate L152)
PROOF_STATUS: FROZEN_UNPROVED (isSYMHEpsSol_unique, once frozen as DRAFT_SORRY)
```

| Declaration | Verdict |
|---|---|
| `pairKernel` | PASS (orientation correct; junk branch never reached in use, F1) |
| `noisePathIntegral` | PASS (`rfl` against the bracketed integration-by-parts formula) |
| `IsNoiseApprox` | PASS (faithful to L1696–1697 under R-028 (2)–(6); junk harmless for ρ ∈ 𝒫, F2) |
| `noiseConn` | PASS (the 𝔤² component of 𝒴 = 𝔤² ⊕ V, R-018 D1) |
| `noiseHiggs` | PASS (the V component) |
| `covCodiff` | PASS (∇_A^*C = −Σ_j ∇_{A,j}C_j by `rfl`; sign agrees with L7698–7699, proved) |
| `symhEpsRhsConn` | PASS (`rfl` against bracketed L1709; equals coordinate form L7698, proved) |
| `symhEpsRhsHiggs` | PASS (`rfl` against bracketed L1710–1711; equals L7699, proved; mass inside C^Φ) |
| `IsSYMHEpsSol` | PASS (exactly the R-028 (7) class) |
| `isSYMHEpsSol_unique` | PASS; EXCESS 0; plausibly TRUE, not proved in the source (F3) |

## Check 1: declaration fidelity

- `IsNoiseApprox` (L70–75): kernel K(s, y) = ρ′_ε(t−s)·q(s, y; t, x), the operator applied to the
  noise value at the source point (as L1696, and as `IsFundamentalSolOn`'s
  φ(t, x) = ∫ p(s, y; t, x) φ_s(y) dy). Times t ∈ (0, T] (R-028 (6)); limit as r ↓ 0 along
  `𝓝[>] 0` (option A, R-028 (2)); ρ and ε arbitrary (R-027 (3)).
- The 𝔤² component pairs with q and `IsCovHeatKernelCurv S S.bracket`; the V component with p and
  `IsCovHeatKernel (coeLM ∘ ρStar)` (both elaborate, check 7). `S.bracket` is used in `covCodiff`,
  in ∇_A∇_A^* and via `covDivCurvature`; `coeLM ∘ ρStar` in Δ_A Φ and in ∇_{A,k}Φ inside 𝐁;
  `S.ρStar` applied to ∇_A^*(A−B) acting on Φ.
- C^A acts componentwise on A − B. `S.mass` does not appear: correct, since the mass is inside
  C^Φ (L1715; `renormPhi` already contains −𝖬).
- `IsSYMHEpsSol` (L121–138) matches R-028 (7) item by item: T > 0; A, Φ C^∞ on
  `Ioc 0 T ×ˢ univ` through `torusProj`; `HasDerivAt` at times in `Ioo 0 T`;
  `IsContNegHolderOn (-κ) (Icc 0 T)` extensions with value A₀ / Φ₀ at 0, represented by
  A(t) / Φ(t) for t ∈ (0, T]; ∃ C, t^{κ/2}‖Φ t x‖ ≤ C; ∃ C, ‖A t x − B t x‖ ≤ C (no weight).
- No stray auto-bound binders (`#check` of the elaborated signatures of `isSYMHEpsSol_unique`,
  `IsNoiseApprox`, `IsSYMHEpsSol`).

## Check 2: `rfl` bracket checks (all elaborated)

The auditor's own fully bracketed transcriptions:

```lean
noncomputable def myCodiff (act : 𝔤 →ₗ[ℝ] E →ₗ[ℝ] E) (A : Torus2 → OneFormVal 𝔤)
    (C : Torus2 → OneFormVal E) (x : Torus2) : E :=
  -(∑ j : Fin 2, (torusPartial j (fun y => C y j) x + act (A x j) (C x j)))
example : covCodiff act A C x = myCodiff act A C x := rfl

noncomputable def myRhsConn (S) (CA) (A B) (Φ) (ξε) (x) : OneFormVal 𝔤 :=
  ((((-(covDivCurvature S A x))
      - (WithLp.toLp 2 (fun k => covD S.bracket A k (myCodiff S.bracket A (fun y => A y - B y)) x)))
      + (WithLp.toLp 2 (fun k =>
          bil S (Φ x ⊗ₜ[ℝ] covD ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A k Φ x))))
      + (WithLp.toLp 2 (fun k => CA ((A x - B x) k))))
    + (ξε x)
example : symhEpsRhsConn S CA A B Φ ξε x = myRhsConn S CA A B Φ ξε x := rfl

noncomputable def myRhsHiggs (S) (CΦ) (A B) (Φ) (ζε) (x) : V :=
  ((((covLap ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) A Φ x)
      + (S.ρStar (myCodiff S.bracket A (fun y => A y - B y) x) (Φ x)))
      - ((‖Φ x‖ ^ 2) • (Φ x))) + (CΦ (Φ x))) + (ζε x)
example : symhEpsRhsHiggs S CΦ A B Φ ζε x = myRhsHiggs S CΦ A B Φ ζε x := rfl

noncomputable def myPath (w) (K) (r t : ℝ) : E :=
  ((pairKernel (w t) (K t)) - (pairKernel (w r) (K r))) -
    (∫ s in r..t, pairKernel (w s) (fun y => deriv (fun s' => K s' y) s))
example : noisePathIntegral w K r t = myPath w K r t := rfl
```

Coordinate-form cross-check (L7698–7699), proved with a helper `torusPartial_neg` (via
`deriv.neg`):

```lean
example (k : Fin 2) : symhEpsRhsConn S CA A B Φ ξε x k =
    (∑ j, covD S.bracket A j (fun y => curvature S A y j k) x)
    + covD S.bracket A k (fun z => ∑ j, covD S.bracket A j (fun y => A y j - B y j) z) x
    + bil S (Φ x ⊗ₜ[ℝ] covD (coeLM ∘ ρStar) A k Φ x) + CA (A x k - B x k) + ξε x k
-- proved: unfold covCodiff, pull the minus sign through covD, then simp only
example : symhEpsRhsHiggs S CΦ A B Φ ζε x =
    covLap (coeLM ∘ ρStar) A Φ x - S.ρStar (∑ j, covD S.bracket A j (fun y => A y j - B y j) x) (Φ x)
    - ‖Φ x‖ ^ 2 • Φ x + CΦ (Φ x) + ζε x        -- proved: simp only; rfl
```

So with ∇_A^*C = −Σ_j∇_{A,j}C_j: −∇_A^*F_A = Σ_j ∇_{A,j}F_{jk} (as `covDivCurvature`, L2632, and
L7698), −∇_A∇_A^*(A−B) = +∇^k∇^j(A−B)_j and (∇_A^*(A−B))Φ = −(∇^j(A−B)_j)Φ. The invariant form
(L1709–1710) and the coordinate form agree.

## Check 3: concrete-value probes (all proved, no `sorry`)

(a) `pairKernel` against a function:

```lean
lemma pairKernel_of_isRepresentedBy [CompleteSpace E] (u : TestDual E) (f : Torus2 → E)
    (hu : IsRepresentedBy u f) (K : Torus2 → E →L[ℝ] E)
    (hK : ∀ a b, (fun y => inner ℝ (stdOrthonormalBasis ℝ E b) (K y (stdOrthonormalBasis ℝ E a)))
      ∈ testFunctions)
    (hint : ∀ a b, Integrable (fun y =>
      inner ℝ (stdOrthonormalBasis ℝ E b) (K y (stdOrthonormalBasis ℝ E a)) • f y)) :
    pairKernel u K = ∫ y, K y (f y)
```

Proved via `integral_inner`, `integral_finsetSum`, `integral_smul_const` and the pointwise
expansion K y (f y) = Σ_a Σ_b (⟨e_b, K y e_a⟩⟨f y, e_a⟩) e_b. So K(y) acts on u(y), the
orientation of L1696, with the same Lebesgue measure on 𝕋² as `IsRepresentedBy`,
`IsFundamentalSolOn` and the `IsCylindricalWiener` covariance.

(b) Right-hand sides at A = B, Φ = 0: `symhEpsRhsConn S CA A A (fun _ => 0) ξε x =
-covDivCurvature S A x + ξε x` (Yang–Mills flow plus noise) and
`symhEpsRhsHiggs S CΦ A A (fun _ => 0) ζε x = ζε x`.

## Check 4: junk values (t ∈ (0, T], r ∈ (0, t), s ∈ [r, t]; q a kernel satisfying `IsCovHeatKernelCurv`/`IsCovHeatKernel`; ρ ∈ `mollifierClass`)

- ρ′_ε is evaluated only at t − s ≥ 0. Proved: `deriv_rho_zero : ρ ∈ mollifierClass →
  deriv ρ 0 = 0` (smoothness on ℝ, R-027 (1); ρ = 0 on [0, 1]; uniqueness of the derivative within
  `Ici 0`), hence `deriv (rhoEps ρ ε) 0 = 0` for every ε.
- Boundary term at s = t: K(t) = ρ′_ε(0)·q(t, ·; t, x) = 0, although the diagonal value is off the
  kernel's domain. Proved: `pairKernel u (fun _ => 0) = 0` and K(t) = 0 for ρ ∈ 𝒫.
- `dite` in `pairKernel`: never reached in use. At s = r ∈ (0, t), `IsFundamentalSolOn` gives joint
  C^∞ on {0 < s < t ≤ T}; for fixed (t, x) the slice s ∈ (0, t) is open, so y ↦ q(r, y; t, x) is
  C^∞ through `torusProj`. For s ∈ (r, t), the s-derivative of a function C^∞ on an open set is
  again C^∞ in y, and the derivative of ρ_ε is smooth. It could only be reached at s = t.
- `deriv` at s = t: the two-sided derivative sees s′ > t (q off its domain, ρ unconstrained at
  negative arguments), so it may be junk, but only at one point of the integral. On (t − ε², t)
  the kernel is identically 0 (ρ′ = 0 on (0, 1)).
- Interval integral: the integrand is continuous on [r, t) and 0 near t. For s ↦ w(s)(φ(s)) with
  φ(s) varying in C^k, `IsCylindricalWiener.isDistribution` (uniform order and constant on
  [0, T]) together with path continuity gives joint continuity; also for `shiftNoise` and its
  components. So it is a genuine Riemann integral, not the junk 0.
- Limit filter: for t > 0, `𝓝[>] 0` eventually forces r < t.
- ε = 0: `rhoEps ρ 0` is the constant ρ(0) = 0, so the approximation is 0; never used, since the
  theorems take ε = 2^{−k}.
- For ρ ∉ 𝒫, the boundary term could pick up the junk diagonal value; harmless because the
  theorems impose ρ ∈ 𝒫 (R-028 (6)); see F2.
- Consistency with the source: ξε(t) = 0 for t ≤ ε²; for t ≥ 2ε² the integral does not depend on
  r once r < t − 2ε² (ρ′(2) = 0); only t ∈ (ε², 2ε²) needs the limit.

## Check 5: theorem `isSYMHEpsSol_unique`

| Binder | Bin | Citation |
|---|---|---|
| `S`, κ, T, A₀, Φ₀, CA, CΦ, ξε, ζε | TYPING / SOURCE | L1692–1716; R-028 (8) (C^A, C^Φ arbitrary) |
| B (implicit) | SOURCE | L1693 |
| A, A′, Φ, Φ′ | SOURCE | two solutions, L1716 |
| `hκ : 0 < κ`, `hκ' : κ < 1/2` | STANDING / RULED | κ small (L1049); as the frozen `isInitialClassFlow_unique` (R-022 (9)) |
| `hB : IsInitialClassFlow S κ T A₀ B` | SOURCE + RULED | L1693 ("B as in (main:eq-initial-class)"); R-028 (9) |
| `h`, `h'` | SOURCE + RULED | class of R-028 (7) |

**EXCESS 0. Missing hypotheses: none.** G-covariance of C^A, C^Φ, finiteness of ‖Φ₀‖ in the
covariant Hölder norm and ρ ∈ 𝒫 are irrelevant to uniqueness (the forcings are common to both
solutions and cancel). `hB` is needed: with an arbitrary B the coefficients are uncontrolled.
Not vacuous or degenerate: T ≤ 0 makes `IsSYMHEpsSol` false (harmless); an arbitrary non-smooth
forcing only makes the statement vacuous (a C^∞ solution forces ξε = ∂_tA − RHS to be smooth on
(0, T)); the conclusion on (0, T] is right (at 0 both equal the data).

**Truth judgement: PLAUSIBLY TRUE; no counterexample; the paper gives no proof.** Sketch: let
D = (A − A′, Φ − Φ′). Rewrite every (gradient of a solution) × D term by the product rule as a
divergence of (coefficient × D) minus (coefficient × ∇D), e.g.
[D_j, ∇^kC′^j] = ∇^k[D_j, C′^j] − [∇^kD_j, C′^j], and likewise 𝐁(D_Φ ⊗ ∇Φ′) and ρ_*(∇^jC′_j)D_Φ.
Then D solves a linear system (∂_t − Δ_B − 2F_B)D = b·∇D + ∇·(b′D) + cD whose coefficients are
controlled by the class bounds alone: |b|, |b′| ≲ 1 + t^{−κ/2}, |c| ≲ t^{−κ}, |F_B| ≲ t^{−(1+κ)/2},
all integrable at 0 (this matters because the forcing is arbitrary and the solutions' gradients are
uncontrolled). The natural route is duality with the backward adjoint covariant equation (as in
Aronson-type uniqueness for bounded drift): ⟨D(t), ψ⟩ = ⟨D(t₀), v(t₀)⟩ with D(t₀) → 0 in 𝒞^{−κ}
and D_C bounded, hence weak-* convergent. This needs v(t₀) → v(0) fast enough and v(0) ∈ 𝒞^{κ+};
with the paper's source-derivative loss min(s, t−s)^{−1/2} (prop L4734–4742) the adjoint Duhamel
step costs about s^{−1/2}·t, which breaks it. A subcritical bound (such as the improvement in the
source notes) or a negative-norm energy argument is needed. So the statement is believable but its
proof is a substantial research-level obligation (F3). The unweighted bound on A − B and κ < 1/2
are natural: for fixed ε the solution is the deterministic DeTurck flow near 0, and the 𝐁(Φ⊗∇Φ)
forcing ~ t^{−1/2−κ} gives C_ε ~ t^{1/2−κ}, bounded exactly when κ < 1/2.

## Check 6: soundness of R-028 (2)

- **Existence a.s. for each (t, x): sound** (background independent of the noise). At s ↓ 0,
  t − s ≥ ε² and |ρ′_ε| ≲ ε^{−2}; the m = 0 kernel bound with the Grönwall factor
  exp(∫₀ s^{−(1+κ)/2} ds) < ∞ gives ∫₀ᵗ‖K(s)‖²_{L²_y} ds < ∞. For each r the pathwise integral
  equals the Wiener integral a.s. (Itô product rule, deterministic C¹ integrand); both sides are
  continuous in r, so this holds for all r at once. As r ↓ 0, M_r = ∫_r^t K dW is an L²-bounded
  martingale (increments of W on [r, t]), so it converges a.s.
- **Simultaneous existence for all (t, x): plausible.** Only t ∈ [ε², 2ε²] matters (bounded away
  from 0). Kolmogorov / Garsia–Rodemich–Rumsey on (r, t, x) ↦ M_r(t, x) with
  E|M_r − M_{r/2}|² ≲ r and target-derivative bounds (t − s ≥ ε²) give a.s. uniform convergence,
  hence a pointwise limit at every (t, x); the weighted 𝔉-norm factors near s = 0 cost only
  s^{−O(κ)}, absorbed by the r^{1/2} gain.
- **Option (A) is needed: agreed.** ∂_sK involves ∂_s q = (two covariant source derivatives) q;
  pairing with W(s) (regularity 𝒞^{−1−}, size ~ s^{1/2}) costs about 1+ more source derivatives;
  with the min(s, t−s)^{−m/2} loss the integrand is about s^{−1−}, not integrable. Absolute
  convergence is not available from the paper's bounds; the improper limit is the safe choice.
- **Also owed later:** `IsSYMHEpsSol` requires C^∞ solutions, so the main theorems also need ξε
  C^∞ on (0, T) × 𝕋² a.s. Plausible: ρ is flat at 0 from the right, so ∂_t of ∫_0^t K_t dW has no
  K_t(t)·ξ(t) term, and the transition near t = ε² is smooth (ρ′ vanishes to infinite order at 1).

## Check 7: usability sketch (elaborates with no type mismatch)

```lean
open MeasureTheory in
example (S : YMHSetting n 𝔤 V) (κ : ℝ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Ω → ℝ → TestDual (NoiseSpace 𝔤 V)) (tm tm1 : Ω → WithTop NNReal)
    (A : Ω → ℝ → TestDual (OneFormVal 𝔤)) (Φ : Ω → ℝ → TestDual V)
    (Aplus : Ω → TestDual (OneFormVal 𝔤)) (Φplus : Ω → TestDual V) : Prop :=
  ∀ ρ ∈ mollifierClass, ∀ᵐ ω ∂P, ∀ s s1 : NNReal, tm ω = s → tm1 ω = s1 →
    ∀ B, IsInitialClassFlow S κ ((s1 : ℝ) - s) (Aplus ω) B →
    ∀ q, IsCovHeatKernelCurv S S.bracket ((s1 : ℝ) - s) B q →
    ∀ p, IsCovHeatKernel ((ContinuousLinearMap.coeLM ℝ).comp S.ρStar) ((s1 : ℝ) - s) B p →
    ∃ ξε : ℕ → ℝ → Torus2 → OneFormVal 𝔤, ∃ ζε : ℕ → ℝ → Torus2 → V,
      (∀ k : ℕ, IsNoiseApprox ρ ((2:ℝ) ^ (-(k:ℤ))) ((s1:ℝ) - s) q
          (fun t => noiseConn (shiftNoise W tm ω t)) (ξε k) ∧
        IsNoiseApprox ρ ((2:ℝ) ^ (-(k:ℤ))) ((s1:ℝ) - s) p
          (fun t => noiseHiggs (shiftNoise W tm ω t)) (ζε k)) ∧
      (∀ k : ℕ, ∃ Aε Φε, IsSYMHEpsSol S κ ((s1:ℝ) - s) (Aplus ω) (Φplus ω) B
          (renormA S ρ ((2:ℝ) ^ (-(k:ℤ)))) (renormPhi S ρ ((2:ℝ) ^ (-(k:ℤ)))) (ξε k) (ζε k) Aε Φε) ∧
      ∀ (Aε : ℕ → ℝ → Torus2 → OneFormVal 𝔤) (Φε : ℕ → ℝ → Torus2 → V),
        (∀ k, IsSYMHEpsSol S κ ((s1:ℝ) - s) (Aplus ω) (Φplus ω) B (renormA S ρ ((2:ℝ) ^ (-(k:ℤ))))
          (renormPhi S ρ ((2:ℝ) ^ (-(k:ℤ)))) (ξε k) (ζε k) (Aε k) (Φε k)) →
        ∃ (a : ℕ → ℝ → TestDual (OneFormVal 𝔤)) (φ : ℕ → ℝ → TestDual V),
          (∀ k, ∀ t ∈ Set.Ioc (0:ℝ) ((s1:ℝ) - s),
            IsRepresentedBy (a k t) (Aε k t) ∧ IsRepresentedBy (φ k t) (Φε k t)) ∧
          TendstoNegHolderUniformlyOn (-κ) (Set.Ioc 0 ((s1:ℝ) - s)) a (fun t => A ω (s + t)) atTop ∧
          TendstoNegHolderUniformlyOn (-κ) (Set.Ioc 0 ((s1:ℝ) - s)) φ (fun t => Φ ω (s + t)) atTop
```

Glue that matters only at the theorem stage: turning the random window `WithTop ℝ≥0` into real
times; lifting the solutions to distributions through ∃ + `IsRepresentedBy`; choosing "∀ k"
versus "for all sufficiently large k" for existence (already noted in the source notes). The
kernel types line up: `IsCovHeatKernelCurv` at E = 𝔤 gives q valued in
`OneFormVal 𝔤 →L OneFormVal 𝔤`, which is what `IsNoiseApprox` expects at E = `OneFormVal 𝔤`.

## Check 8: hygiene

Exactly one `sorry` (L152). No forbidden construct (`grep`; "constant" only in comments;
`open Classical in` is allowed). Module form correct (`module`, `public import`s,
`@[expose] public section`); 156 lines. Docstring line citations checked (nit F5).

## Findings (none blocking)

- **F1 (NON-BLOCKING): `pairKernel` has no frozen characterization.** It relies on
  `stdOrthonormalBasis` and a `dite` fallback. Fix: add the probe-proved
  `pairKernel_of_isRepresentedBy` (check 3a) as a sorry-free companion, plus a basis-independence
  lemma (when all entries are test functions), like `casimir_basis_indep`.
- **F2 (NON-BLOCKING): junk values are harmless only for ρ ∈ 𝒫.** Fix: add to the
  `IsNoiseApprox` docstring "For ρ ∈ 𝒫, ρ′_ε(0) = 0, so the term at s = t vanishes; the kernel is
  evaluated off its domain only at the single point s = t of the integral."
- **F3 (NON-BLOCKING): the uniqueness proof is research-level.** The source asserts uniqueness
  (L1716) without a proof or a named class; the proof needs subcritical source-derivative bounds
  near s = 0 or an equivalent argument. Fix: mark the graph node SOURCE_GAP when the dependency
  graph is built (as R-005 did for an unproved source step); keep the theorem `DRAFT_SORRY`.
- **F4 (NON-BLOCKING): obligations owed by the main theorems:** a.s. existence of the forcings for
  all (t, x) at once, smoothness of ξε, ζε on (0, T) × 𝕋², and existence of the ε-solutions.
  Fix: record them as owed proof obligations in `PROGRESS.md`, not as hypotheses.
- **F5 (NON-BLOCKING, cosmetic):** the `symhEpsRhsHiggs` docstring cites L1710; the formula spans
  L1710–1711. Fix: `` (`main:eq-SYMH-eps`, L1710–1711; ``.
- **F6 (NON-BLOCKING): theorem file format at freezing.** Use the DRAFT anchor layout of
  `IsInitialClassFlowUnique.lean` (plain `public section`, `FROZEN_ANCHOR_*` markers, each split
  file importing only what it needs), and carry `open Classical in` over to the `pairKernel` file.

**EXCESS count for `isSYMHEpsSol_unique`: 0. Truth judgement: plausibly TRUE; no proof in the
source.**

## Orchestrator note (after the audit)

Draft 2 (`formalization/candidates/StreamE.lean.txt`, sha256
`523334adc0414a5a94e21c072a5d37d1c07e9083e83c3b24079097fb8386d46d`, 158 lines) applies F2 (the
sentence added to the `IsNoiseApprox` docstring) and F5 (L1710 → L1710–1711 in the
`symhEpsRhsHiggs` docstring), docstrings only. Checked by `diff` against draft 1 (exactly these
two hunks) and by elaboration (`nice -n 5 lake env lean`, one `sorry` warning, the theorem body).
F1 is put to Sky Cao. F3 (SOURCE_GAP at graph time), F4 (owed obligations in `PROGRESS.md`) and
F6 (DRAFT anchor layout) are applied at the freeze.
