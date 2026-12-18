# The Erdős–Sauer bound on fifteen vertices in rank three

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Arithmetic checks](ci/check.py) · [Lean statements](formal/Bridge.lean) · [Public workflow](https://github.com/Javilop/erdos-719-fifteen-vertices/actions/workflows/verify.yml)

For a simple triple system on fifteen points, let $h$ count its triples and $m$ be the maximum number of tetrahedra sharing no triple. A tetrahedron consists of the four triples on a four-set. We prove

$$h-3m\le\mathrm{ex}_3(15,K_4^{(3)}).$$

Each packed tetrahedron replaces four singleton parts with one part. This gives the required partition at order fifteen, extending the [result through fourteen](https://github.com/Javilop/erdos-719-fourteen-vertices/tree/b7072efdcd9248149d115a23e9cab6c6e18857bc). The contribution is a bounded case of [Erdős Problem 719](https://www.erdosproblems.com/719). It leaves the extremal number symbolic.

## Why average twice?

Pick a point and pack some tetrahedra through it. On the other fourteen points pack surviving tetrahedra using a random copy of a fixed design. Now average over the first choice of tetrahedra. A triple that occurs in many tetrahedra also occurs in many of the first choices. Counting both effects gives a sum of squares that can be bounded by examining missing triples.

This argument gives a separate, unconditional packing inequality for fifteen points,

$$2816h\le891835+4290m.$$

In particular, any 360 triples on fifteen points contain 29 tetrahedra with pairwise disjoint sets of triples. The paper gives the designs and all calculations for this inequality in Sections 2, 3 and 6.

## Dependencies of the decomposition proof

Section 4 uses two inputs.

- [Theorem 1 on fourteen vertices](https://github.com/Javilop/erdos-719-fourteen-vertices/blob/b7072efdcd9248149d115a23e9cab6c6e18857bc/paper.pdf) bounds the decomposition cost after deleting a vertex and a packing in its link. [Verification record](https://github.com/Javilop/erdos-719-fourteen-vertices/actions/runs/50192377610).
- [Theorem 1 on nine packed triples](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.pdf) bounds the pair cover of any triple family of packing number at most nine. [Verification record](https://github.com/Javilop/erdos-719-link-covers/actions/runs/50181211500).

The source repositories describe their finite checks and the precise scope of their Lean reductions. The argument here uses the stated mathematical results, including the finite checks. The link argument builds on [C. Davis and contributors](https://github.com/1337isnot1337/solved-conjectures/blob/9a18b679ae4035ffba65a6470a998b47b4fe9e46/research/erdos-719-clique-decomposition/LINK-REDUCTION.md).

## Reproduce the checks

Use Python 3.10 or later with its standard library. From the repository root on Linux run

```sh
sha256sum --check SHA256SUMS
python3 -B -O ci/check.py > actual.txt
diff -u counts.txt actual.txt
```

On macOS use `shasum -a 256 -c SHA256SUMS` for the first command. Tectonic can rebuild the article from `paper.tex`.

The script checks every face of each design, the multiplicity identities, the local square bound, affine coefficients and the terminal integer ranges. It checks the graph constraints with the quadratic bound directly as an independent alternative to the linear estimates in the paper. It also tests the counting identities on fifteen example systems and rejects nine corrupted inputs. Those examples are regression tests. The mathematical argument for arbitrary systems is in the article. The arithmetic workflow checks the new calculations and does not rerun the previous papers.

## Lean 4.33.1

The [bridge](formal/Bridge.lean) gives the conclusions in terms of finite families. Its five underlying definitions match the pinned Google DeepMind source. The [comparison script](ci/upstream.py) checks those definitions and the restricted conclusion against the original problem.

* `Sauer.Links.Missing.fifteen_inequality` in [DenseFifteen](formal/DenseFifteen.lean) proves the linear inequality for every triple system on fifteen points. `Sauer.Links.twenty_nine_packed` proves the existence statement for the 360-edge corollary. Neither theorem uses a finite-check hypothesis.
* `Sauer.Links.Fifteen.gap` in [Turangap](formal/Turangap.lean) proves the extremal-number increment of at least 51 without additional hypotheses.
* `Sauer.Links.Fifteen.numeric_fifteen` in [Fifteen](formal/Fifteen.lean) and `Sauer.Links.through_fifteen_points` in the bridge prove the cost and decomposition results under the four previously stated [finite inputs](formal/Twenty.lean). These are `NineCheck`, `LinkGraphCheck`, `CutGraphCheck` and `DeletionCheck`. The external enumerations are in the linked projects. The kernel checks the implications with the inputs as explicit premises.

The formal proof averages over the 35 lines on fifteen points, intersecting each copy with the link. Restricting to the fourteen points distinct from the chosen vertex keeps 28 lines. In the second moment calculation the proof uses the squared deficit bound $(12-c_f)^2\leq 3\sum_{i\subset f}a_i^2$, where the sum runs over the three pairs in $f$. The [local bounds](formal/SquareBound.lean) and [summation](formal/TripleVariance.lean) eliminate the explicit correction variables.

With Lean and Lake 4.33.1 on the path, run the following from the repository root in a fresh checkout.

```sh
python3 -B ci/upstream.py --upstream
python3 -B ci/fetch.py
cd formal
lake exe cache get $(cat MathlibModules.txt)
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean > axioms.txt
python3 -B ../ci/upstream.py --axioms axioms.txt
python3 -B ../ci/negative-lean.py
lake env leanchecker --fresh -v Audit
```

The formal workflow builds 121 project modules. It checks all 551 axiom reports, accepts 33 unaltered copies of proof statements and requires the same proofs to reject 33 changes. These controls check that particular proofs depend on their statements. A failed control does not by itself disprove a stronger mathematical assertion.

## Attribution and licensing

Javi Lopez used OpenAI Codex extensively in the research, proof development, coding, testing and writing. The paper and original exposition are [CC BY 4.0](LICENSE-DATA). The original verification code is [MIT](LICENSE). See [sources and dependencies](THIRD-PARTY-NOTICES.md).
