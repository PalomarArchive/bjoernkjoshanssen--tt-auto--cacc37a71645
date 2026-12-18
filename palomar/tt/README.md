# Truth-table rigidity verification

This package selects [`TT.rigidity`](../../RequestProject/TT/Rigidity.lean). The
[proof guide](../../TT_RIGIDITY.md) explains the mathematics. The theorem
quantifies over all order automorphisms of the truth-table degrees.

## Palomar inputs

| Field | Value |
| --- | --- |
| Repository | `bjoernkjoshanssen/tt-auto` |
| Commit | The full 40-character SHA of the verified revision |
| Project | Repository root (leave the project path empty) |
| Comparator configuration | `palomar/tt/comparator.json` |
| Formalization metadata | `palomar/tt/formalization.yaml` |
| Selected theorem | `TT.rigidity` |

Use these two explicit paths together. The default files at the root
belong to the existing pairwise Turing-cone registration
[PALOMAR-2026-11-09-000019 v2](https://palomar-registry.org/entry?id=PALOMAR-2026-11-09-000019&version=2).
The truth-table result has a distinct mathematical statement and a separate
Comparator path. Leave the existing-registration field empty for its first submission.

## What to review

[TTChallenge.lean](../../TTChallenge.lean) imports only Mathlib. It specifies
the oracle program language, evaluation, totality for all oracles, and
the partial order obtained by identifying mutually reducible reals.
Its only deliberate proof hole is the advertised rigidity theorem.
The program encoding preceding evaluation keeps Lean's generated pattern
matcher consistent across the two environments. In the solution, program
substitution lives in a later module and gets a fresh matcher. In the
single-file Challenge, `bootstrap.genMatcherCode false` is scoped just to
substitution so that it also gets its own matcher. This affects code
generation. The kernel still checks every supporting definition and proof.

[TTSolution.lean](../../TTSolution.lean) imports the actual proof without
importing either Challenge. The axiom audit checks both the unconditional
statement and the intermediate Borel representation result. Comparator
selects just the unconditional theorem.

## Reproduce locally

Use the pinned toolchain on Linux with bubblewrap and user namespaces
available. Run these commands from the repository root.

```bash
set -euo pipefail
lake exe cache get
python3 scripts/check-palomar.py
python3 scripts/check-formalization.py
lake build TTChallenge TTSolution
lake env lean scripts/CheckTTRigidity.lean | tee .lake/tt-axioms.txt
python3 scripts/check-axioms.py --tt .lake/tt-axioms.txt
bash scripts/verify-comparator.sh --tt
git rev-parse HEAD
```

The local comparator wrapper runs Lean's checker, con-ron and NanoDa.
The submitted JSON leaves the kernel selection to Palomar.
The [pinned mechanical preflight](../../.github/workflows/tt-palomar.yml)
uses the exact pull request head or manually dispatched commit. It performs
no registry submission. If a merge produces a different SHA, run preflight
again on that SHA before selecting it. The maintainer can then review the
metadata and decide whether to submit through [Palomar](https://submit.palomar-registry.org/).
