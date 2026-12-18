# Rigidity of the truth-table degrees

[RequestProject/TT/Rigidity.lean](RequestProject/TT/Rigidity.lean) proves both statements below.

```lean
import RequestProject.TT.Rigidity

open TT

example (π : TTDegree ≃o TTDegree) : InducedByBorel π := inducedByBorel π
example (π : TTDegree ≃o TTDegree) : π = OrderIso.refl TTDegree := rigidity π
```

The order is the repository's existing quotient of Cantor space by mutual truth-table reducibility. In [Defs.lean](RequestProject/TT/Defs.lean), a reduction is witnessed by a single oracle program total on every oracle and every input. The automorphism is an arbitrary order isomorphism of this quotient with itself. No fixed cone, representation, jump operation, or regularity hypothesis is supplied.

## Check the result

With the pinned Lean toolchain, run

```sh
lake exe cache get
lake build RequestProject.TT.Rigidity
lake env lean scripts/CheckTTRigidity.lean
```

The [audit](scripts/CheckTTRigidity.lean) imports the final module, checks the two types, and prints the transitive axioms for the main results and four intermediate steps. The expected list is `propext`, `Classical.choice`, and `Quot.sound`. The independent Palomar challenge and comparator at the repository root concern a different theorem about Turing cones.

## How the proof works

Write $[X]$ for a truth-table degree, $\oplus$ for recursive join, and $+$ for 2-adic addition on the space $C$ of binary sequences. A computable pairing function packs countably many columns into one real. All references to meets below assert their universal property only where the meet exists.

### 1. Countably many Borel guesses without a fixed cone

The key lemma in [Mask.lean](RequestProject/TT/Mask.lean) is `TT.Rigidity.independent_columns`. If $G$ is a packed array with columns $G_i$, let $M(G,Y)$ keep column $i$ when $Y(i)=1$ and replace it by zeros otherwise. Some single array satisfies

$$
\forall Y\,\forall i\quad G_i\leq_{\rm tt} M(G,Y)\ \Longleftrightarrow\ Y(i)=1.
$$

The forward implication must hold even for selectors chosen after seeing $G$. For fixed $i$ and total tt-functional $\Phi$, the bad arrays are the projection of

$$
\{(G,Y): Y(i)=0,\ \Phi(M(G,Y))=G_i\}.
$$

This set is closed by continuity, and its projection is closed by compactness of the selector space. In any cylinder one can extend the specified prefix so that column $i$ has a noncomputable tail and all other columns are zero beyond the prefix. Every mask omitting $i$ is then computable. Hence the bad set is nowhere dense. Intersect the dense open complements for the countably many pairs $(i,\Phi)$. The reverse implication is column extraction.

Now fix $\pi$. Choose $B,A_i$ representing $\pi^{-1}[G]$ and $\pi^{-1}[G_i]$. Given $[Y]=\pi[X]$, take $[W]=\pi^{-1}[M(G,Y)]$. Preservation of joins and the tt-computability of masking give

$$
[W]\leq [B\oplus X],\qquad Y(i)=1\ \Longleftrightarrow\ A_i\leq_{\rm tt} W.
$$

For some $\Phi$ we have $W=\Phi(B\oplus X)$. Thus the maps sending $X$ to the characteristic sequence of $\{i:A_i\leq_{\rm tt}\Phi(B\oplus X)\}$ form a countable Borel family covering the desired outputs. Reducibility is Borel because it is a countable union of closed graphs. We have yet to show how to choose a correct candidate measurably.

### 2. One guess for a whole generic list

[GenericMeet.lean](RequestProject/TT/GenericMeet.lean) tests whether $[Z]$ is the greatest lower bound of $[A],[D]$ by testing the lower bound and then all common outputs $\Phi(A)\leq_{\rm tt}D$. Trying these outputs in countable order gives a Borel meet selector with a default off its domain.

The generic meet criterion uses a perturbation. For two fixed reductions the equality of their outputs is closed, so generically any equality persists in a neighborhood. If one can vary the first input there to become reducible to $Z$ while holding the second fixed, the common output must be reducible to $Z$ as well.

[GenericList.lean](RequestProject/TT/GenericList.lean) groups successive entries of a list into rows $(G_i,H_i)$. Let $D$ pack the sums $G_i+H_i$ and $E$ pack the $H_i$. Generically, for all $i$,

$$
[G_i\oplus D]\wedge [E]=[H_i].
$$

Indeed $H_i$ is recoverable by subtraction. To apply the perturbation criterion, replace the packed sums by a nearby computable real and recover the new first entries by subtraction, leaving the second entries fixed. The same argument on the shifted rows $(H_i,G_{i+1})$ works because the shift is continuous and open.

Guess images of just five parameters, namely $G_0$, the two packed arrays, and the two shifted arrays. Iterating the join and meet steps gives a countable family of Borel maps such that generically **one map works at every row**. No measurability of its correctness set was used.

### 3. Compare two lists

[TranslatedList.lean](RequestProject/TT/TranslatedList.lean) pairs a list $U$ with a sequence of real labels $S$ and forms $V$ by adding $S_i$ to both entries of row $i$. Each label space carries the discrete topology. The product is completely metrizable and may be nonseparable. In particular, for an arbitrary representative $p$ of $\pi$, the map $S\mapsto p(S_i)$ is continuous.

For rows $a,b$, let $L(a,b)$ be the meet of the two coordinatewise joins. Generically $L(U_i,V_i)=[S_i]$ by the perturbation criterion. For two candidate maps $F,K$ test at every row that

* $L(F(U)_i,K(V)_i)=[p(S_i)]$, and
* for a zero label the two output rows agree coordinatewise in degree.

These tests have the Baire property, and their countably many success sets cover a comeager set. One pair works generically on a nonempty open rectangle.

[CompareRows.lean](RequestProject/TT/CompareRows.lean) shrinks the rectangle to leave some row $j$ unrestricted. For any $X$, translate that row of $U$ by $X$ and swap the labels $X$ and $0$ at $j$. On the open slice $S_j=X$ this homeomorphism leaves $V$ unchanged. Use the first test before the change and the second after it. Writing $T_X$ for the one-row translation, this gives

$$
L(F(U)_j,F(T_XU)_j)=\pi[X].
$$

For each $X$ the identity holds for comeager many $U$ in one fixed nonempty open set. The exceptional set may depend on $X$. To descend from the product, a nonmeager failure set in the list coordinate would be comeager on a smaller open set. The product of that open set with the label slice contradicts the two tests. This avoids any use of a countable basis for the labels.

### 4. Select a correct guess

[CategoryQuantifier.lean](RequestProject/TT/CategoryQuantifier.lean) proves by Borel induction that meagerness of a section in a fixed open set is a Borel condition on the parameter. Here the variable being quantified over is the list $U$, which has a countable basis.

For a Borel candidate $f$, test the last displayed equality with $[f(X)]$ in place of $\pi[X]$. Uniqueness of the meet implies that the test succeeds on a nonmeager set within the open set exactly when $[f(X)]=\pi[X]$. [Rigidity.lean](RequestProject/TT/Rigidity.lean) chooses the first correct candidate and applies the existing `TT.eq_refl_of_inducedByBorel` from [Borel.lean](RequestProject/TT/Borel.lean).

## Mathematical context

The alternating join and meet construction is motivated by the Mytilinaios–Slaman coding pattern in [Anderson, Theorem 4.1](https://arxiv.org/abs/0805.0005). Anderson's Theorem 4.3 would give a shorter route to the initial countable family by bounding $\pi[X]$ by $[X\oplus B]$ for a fixed $B$. The masked-column construction proves the covering property directly. The final Borel rigidity implication uses the repository's formalization of the work in [Kjos-Hanssen, Baire measurable functions and automorphisms of the truth-table degrees](https://arxiv.org/abs/2610.16059).
