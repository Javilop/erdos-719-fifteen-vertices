# Sources and scope

The paper cites the original question of Erdős and Sauer, the link reduction of C. Davis and contributors and the two earlier results used in Section 4. Links to the precise revisions and verification records are in the [README](README.md).

The four-set constructions on twelve, thirteen and fourteen points are those in [Section 10 of Javi Lopez, Packing nine triples and nineteen four-sets](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.pdf). The 28 triples are obtained by deleting a point from the classical binary projective Steiner triple system. The tests reconstruct the designs from the descriptions in the paper.

The verification script uses the Python standard library. GitHub Actions uses the checkout and artifact actions at the revisions specified in the workflow. No external solver is required for the new arithmetic checks.

The Lean source is adapted from [the previous project](https://github.com/Javilop/erdos-719-fourteen-vertices/tree/b7072efdcd9248149d115a23e9cab6c6e18857bc/formal). The original parts are MIT-licensed. The five definitions in [Statement.lean](formal/Statement.lean) come from Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/7f9b65c76dcfa68df420cf2418345bcdad40c19d/FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean) under the [Apache License 2.0](formal/LICENSE-Formal-Conjectures.txt). The proof imports, namespacing and surrounding declarations were adapted to this project. The upstream definitions themselves are compared verbatim. Lean, Mathlib and their dependencies retain their respective licenses.
