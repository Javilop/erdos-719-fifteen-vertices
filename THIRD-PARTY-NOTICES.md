# Sources and scope

The paper cites the original question of Erdős and Sauer, the link reduction of C. Davis and contributors and the two earlier results used in Section 4. Links to the precise revisions and verification records are in the [README](README.md).

The four-set constructions on twelve, thirteen and fourteen points are those in [Section 10 of Javi Lopez, Packing nine triples and nineteen four-sets](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.pdf). The 28 triples are obtained by deleting a point from the classical binary projective Steiner triple system. The tests reconstruct the designs from the descriptions in the paper.

The verification script uses the Python standard library. GitHub Actions uses the checkout and artifact actions at the revisions specified in the workflow. No external solver is required for the new arithmetic checks.
