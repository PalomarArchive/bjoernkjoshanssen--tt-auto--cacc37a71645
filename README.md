# Rigidity of the truth-table degrees and of Turing cones

This Lean project proves two rigidity results. The root Palomar package
covers the Turing cone theorems. The truth-table proof has its own build
target and axiom audit.

## Truth-table rigidity

[TT.rigidity](RequestProject/TT/Rigidity.lean) proves that every order
automorphism of the truth-table degrees is the identity. The proof constructs
a Borel representative for an arbitrary automorphism, then applies the
existing Borel rigidity theorem. It needs no fixed-cone hypothesis.
See the [proof guide](TT_RIGIDITY.md) for the column coding argument and
the role of Baire category.

```sh
lake build RequestProject.TT.Rigidity
lake env lean scripts/CheckTTRigidity.lean
```

For the independent Challenge, Solution and verification commands, see the
[truth-table Palomar package](palomar/tt/README.md). Both of its configuration
files live under `palomar/tt/`, separate from the root Turing-cone package.

## Pairwise rigidity of principal Turing cones

Palomar registered [version 2 of PALOMAR-2026-11-09-000019](https://palomar-registry.org/entry?id=PALOMAR-2026-11-09-000019&version=2)
on November 11, 2026. The [registered source](https://github.com/bjoernkjoshanssen/tt-auto/tree/99621af8867a5d272b16eb1454a15f59fb43e9ea)
compares both of the following theorems.

```lean
import RequestProject.TuringTwoConeMain

#check OAI.TuringRigidity.TwoConeMain.cones_orderIso_iff
#check OAI.TuringRigidity.TwoConeMain.cone_iso_apply_val
```

The first theorem states

```lean
Nonempty (Set.Ici a ≃o Set.Ici b) ↔ a = b
```

for all Turing degrees `a,b`. The second states that every such isomorphism
fixes every underlying degree: `(e x).val = x.val`. In particular, each cone
has only the identity automorphism. Both statements concern arbitrary order
isomorphisms, without measurability, continuity, determinacy, persistence, or
model-existence hypotheses. These are unrestricted degrees of subsets of the
natural numbers, not just computably enumerable degrees.

[Challenge.lean](Challenge.lean) imports only Mathlib. It independently defines
the ordinary degree quotient and its order, with concrete join and bottom
instances, then states both results. Only the two final theorem proofs are
intentionally omitted. [Solution.lean](Solution.lean) exports the unchanged
proofs from `RequestProject/TuringTwoConeMain.lean` and never imports Challenge.
[comparator.json](comparator.json) selects both statements separately.

The [submission account](PALOMAR.md) describes the mathematical meaning,
proof architecture, provenance, and limitations. The [development account](TWO_CONE_RIGIDITY.md)
describes the two-cone proof in more detail.

### Build and verify the Turing cone package

Lean and every Git dependency are pinned. To verify the two statements, run

```sh
lake exe cache get
lake build Challenge Solution
python3 scripts/check-palomar.py
python3 scripts/check-formalization.py
lake env lean scripts/CheckPalomar.lean
bash scripts/verify-comparator.sh
```

The metadata checker needs PyYAML and jsonschema. Comparator requires Linux,
bubblewrap (`bwrap`), and working unprivileged user namespaces. It uses the
pinned toolchain's `leanchecker`, NanoDa, and con-ron to compare the independent
statements and verify the exported proofs. A build alone is not Comparator.

The **Cone rigidity and Palomar verification** workflow now compares the TWO
new selected results. It also retains the old cone-proof axiom audits as
regression checks. The separate **Two-cone rigidity development** workflow
builds the completed two-cone endpoint and runs its seven audit scripts,
including exact unconditional types with `autoImplicit false`. Only `propext`,
`Classical.choice`, and `Quot.sound` are permitted in the proved results.
Challenge's deliberate proof holes never enter Solution's environment.

### Version history

[Version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-11-09-000019&version=1)
rules out an order isomorphism between the whole Turing-degree structure
and any proper principal upper cone. Its [original source](https://github.com/bjoernkjoshanssen/tt-auto/tree/0d8119a280fa466a6b4ed35f0940a8a526c751d9)
is preserved. Version 2 implies this result by taking the source cone above
the computable degree. The earlier theorem remains available as
`OAI.TuringRigidity.ConeMain.no_nontrivial_cone_iso`.

## Attribution and scope

The cone and two-cone developments were produced with **ChatGPT 6 Pro** under
Bjørn Kjos-Hanssen's mathematical direction. They extensively reuse OpenAI's
DegreeRigidity formalization and methods from Theodore A. Slaman and W. Hugh
Woodin's *Definability in Degree Structures* (2005 manuscript). Exact inherited
provenance and module/codec-port repairs are documented in
[OAI/PORTING.md](OAI/PORTING.md), [formalization.yaml](formalization.yaml), and
[NOTICE](NOTICE). The truth-table development is described in [TT_RIGIDITY.md](TT_RIGIDITY.md).

The proofs use classical Lean foundations. A separate formal derivation in
ZFC or ZF has not been extracted. Independent human review and historical
priority remain distinct questions from successful kernel verification.
The code is licensed under [Apache-2.0](LICENSE). External sources and
dependencies retain their own licenses. Credits do not imply endorsement.

### Inherited Aristotle credit

The original attribution is retained for earlier work, not for the new cone
proofs:

> This project was edited by [Aristotle](https://aristotle.harmonic.fun).

Its suggested co-author credit was:

```text
Co-authored-by: Aristotle (Harmonic) <aristotle-harmonic@harmonic.fun>
```
