---
name: symh-global-onboarding
description: One-time onboarding for a new collaborator on the Lean 4 formalization of `Yang-Mills_Global.tex` (stochastic Yang–Mills–Higgs flow on 𝕋²). Use only when someone is new to the project or explicitly asks to be brought up to speed or for an overview of the project; not needed in routine sessions.
---

# Onboarding (Claude Code entry point)

The onboarding material lives in one agent-neutral file at the repository root, so that it stays
identical for every collaborator and every coding agent. To bring someone up to speed, read
`ONBOARDING.md`, walk them through its setup section (section 1) if their local copy is not set
up yet, and summarize the rest; then point them to `CONTRIBUTING.md` (roles, issues, branches,
merging). Routine sessions need only `AGENTS.md` (loaded through `CLAUDE.md`) and
`formalization/HANDOFF.md`.

Do not copy the onboarding content into this file; edit `ONBOARDING.md` instead.
