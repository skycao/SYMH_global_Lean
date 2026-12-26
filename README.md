# Stochastic Yang–Mills–Higgs on the 2D torus: global theory, formalized in Lean 4

This repository contains the paper

> Bjoern Bringmann, Sky Cao, Martin Hairer, Wenhao Zhao,
> *Construction of the 2D non-Abelian Yang–Mills–Higgs measure via stochastic quantisation*

and a Lean 4 + Mathlib formalization of its two global well-posedness theorems. Both are fully
proved in Lean, with no `sorry` and only Lean's three standard axioms.

The formalization covers part of the paper. In particular, it does **not** include the
construction of the Yang–Mills–Higgs measure itself (see [Scope](#scope)).

## Main results

| Paper | Lean | Content |
|---|---|---|
| `thm:global_soft` (Section 2) | [`YangMillsGlobal.global_soft`](mathlib_project/YangMillsGlobal/Frozen/Main/GlobalSoft.lean) | Global solutions of the stochastic Yang–Mills–Higgs equations, up to gauge transformations at stopping times. All moments of a gauge-invariant norm are bounded uniformly in time, and the long-time bound does not depend on the initial data. |
| `thm:global_hard` (Section 2) | [`YangMillsGlobal.global_hard`](mathlib_project/YangMillsGlobal/Frozen/Main/GlobalHard.lean) | The quantitative version: at the stopping times the solution splits into a smooth and a rough part, with uniform bounds on all moments of both. |

Each file states its theorem in full, with a docstring that explains it in the paper's notation.

Along the way, the project formalizes many of the paper's intermediate statements from
Sections 2–11. In total there are 442 *frozen* declarations, 350 definitions and 92 theorems.
Each was approved by one of the paper's authors. The approvals, and the later approved changes to
headers and formatting, are recorded in [`RULINGS.md`](formalization/RULINGS.md).

## Scope

**Not formalized:**
- the Markov process on gauge orbits and its irreducibility (Section 12);
- the identification of the two dynamics, the strong Feller property, and the existence and
  uniqueness of the invariant measure (Sections 2.4 and 13);
- the statements of Sections 2–11 that are not among the frozen declarations. Some of these, such
  as the pointwise heat kernel theorem `main:thm-pointwise-kernel`, are proved only in the form
  that the global theorems need.

**How the Lean statements read the paper.** Some points had to be made precise. The authors'
decisions are recorded in [`RULINGS.md`](formalization/RULINGS.md). The main ones are:
- the structure group G is a closed connected subgroup of O(n) (R-012);
- the noise is a cylindrical Wiener process with values in periodic distributions, adapted to a
  complete, right-continuous filtration (R-015, R-018, R-029);
- for every mollifier in the paper's class there is a solution that is the limit of the
  corresponding smooth approximations. The solution and the stopping times may depend on the
  mollifier; independence is not part of the statement (R-008, R-029);
- the small parameters are read as "for all sufficiently small values", nested in the paper's
  order (R-010, R-027).

## The two versions of the paper

- [`Yang-Mills_Global.tex`](Yang-Mills_Global.tex) is the version that was formalized. All line
  numbers in the Lean files and records refer to it.
- [`Yang-Mills_Global_revised.tex`](Yang-Mills_Global_revised.tex) is the authors' later revision.
  It takes in many of the corrections and clarifications found during the formalization. Both main
  theorems in Lean also express the revised text. The main difference elsewhere is a small matter
  of convention: the revision measures ∇⁽ᵏ⁾ by the square root of the sum of squared norms, while
  Lean keeps the original sum of norms. The two agree up to a constant factor.
  [`FINDINGS.md`](formalization/FINDINGS.md#lean-statements-and-the-revised-text-2026-12-26) has
  the details.

[`FINDINGS.md`](formalization/FINDINGS.md) lists these findings and what became of each.

## How it was checked

- **Independent proof checkers.** On 2 December 2026, Lean's `lake comparator --paranoid` accepted
  `global_soft` and `global_hard`. It compiled everything from source, Mathlib included, and
  checked the proofs with six kernels. No file under `mathlib_project/YangMillsGlobal/` has changed
  since. The [record](formalization/audits/2026-12-02-comparator-global.md) has the inputs, the
  results and the limits of this check.
- **Axioms.** The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
- **Old comments.** Comments in a few `Section10/` files still describe an earlier draft and
  mention `sorry`. The theorems in those files are proved.
- **Statements.** No proof checker can tell whether a Lean statement says what the paper says. That
  rests on the authors' approvals in [`RULINGS.md`](formalization/RULINGS.md) and on the reviews in
  [`formalization/audits/`](formalization/audits).

## Building

You need `git`, Python 3.10 or later, and [elan](https://github.com/leanprover/elan), on Linux or
macOS. The toolchain is pinned to Lean `v4.36.0-rc2` and Mathlib `v4.36.0-rc2`.

```bash
git clone https://github.com/skycao/SYMH_global_Lean.git
cd SYMH_global_Lean/mathlib_project
lake exe cache get            # download prebuilt Mathlib
lake build YangMillsGlobal    # build the formalization
```

The library has about 1,460 files and 580,000 lines. A build with Mathlib already in place took
about 24 minutes on a 20-CPU machine.

To see the axioms, put this in a file `Check.lean` in `mathlib_project/` and run
`lake env lean Check.lean`:

```lean
import YangMillsGlobal

#print axioms YangMillsGlobal.global_soft
#print axioms YangMillsGlobal.global_hard
```

`scripts/check_all.sh` runs the project's full set of checks and must end with `CHECK-ALL OK`.

## Repository layout

| Path | Contents |
|---|---|
| `mathlib_project/YangMillsGlobal/Frozen/` | The approved statements and definitions |
| `mathlib_project/YangMillsGlobal/` (the rest) | The proofs |
| `mathlib_project/scripts/` | Check scripts |
| `formalization/` | Rulings, findings, audits, progress log and plans |
| `AGENTS.md`, `CONTRIBUTING.md`, `ONBOARDING.md` | How the project was run |
| `figures/`, `*.sty`, `*.cls`, `*.bst`, `Library.bib` | Files used by the paper |

## How the formalization was made

Most of the Lean code was written by AI coding agents, mainly Claude Code and Codex, working under
the authors' direction. The authors approved every frozen statement, and agents that had not
written the work audited it. The issues, pull requests and `formalization/` keep the full working
record, including plans and remarks that were later superseded.

Questions and corrections are welcome as
[issues](https://github.com/skycao/SYMH_global_Lean/issues).

## Citation

Please cite the paper by its authors and title as given above, and link to this repository when you
refer to the formalization.

## Licence

- The Lean formalization is under the
  [PolyForm Noncommercial License 1.0.0](mathlib_project/LICENSE).
- The paper and its figures are not covered by that licence.
- Mathlib and other third-party material keep their own licences.
