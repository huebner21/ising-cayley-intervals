# Lean companion 1.0.0

**Prescribing the Ising critical coupling on Cayley graphs** · K. Hübner

The entry point is [Application.lean](CayleyInterval/Application.lean). Given a susceptibility family satisfying [LampData](CayleyInterval/Crossing.lean) at the temperature in question, the theorem **rational_crossing** constructs a set of choices solving equation (4) at the rational number in (2). The number is defined in ℚ. The degree-six specialization uses the explicit sum with 604 terms and an analytic remainder bound.

This is a partial formalization. Lean checks the statements with their listed hypotheses. The cover and exhaustion modules address the alternative proof in Appendix A. The direct switching argument in §2.2, the graph interpretation of the girth bound in §4.3, the full fixed-temperature statement in Proposition 2 and the Cantor selection in Corollary 3 require the written arguments. In particular there is no theorem in this package assigning a Lean-defined magnetic critical point to the constructed Cayley graph.

## How to reproduce

Lean 4.29.0, mathlib revision 8a178386ffc0f5fef0b77738bb5449d50efeea95. From this directory with Lean and Lake installed, run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
~~~

The first step fetches prebuilt dependencies. A locally cached copy at the pinned revision also works. The delivered source omits the build directory and package cache. The test here used the pinned local dependencies. See the [build log](../Checks/build.txt), [axiom report](../Checks/axioms.txt) and [kernel replay](../Checks/replay.txt).

The 81 named theorem checks report only propositional extensionality, classical choice and quotient soundness. Replay starts from the imported dependencies and rechecks 221 safe declarations in the ten proof modules and their aggregate import. This checks compiled proof terms against Lean's kernel with the imports trusted. The three private helper lemmas are covered by replay. The project includes no proof placeholders or extra axioms.

## Which parts are formal?

| Paper | Proof files and scope | Main inputs still required |
| --- | --- | --- |
| (4) | [Magnetic](CayleyInterval/Magnetic.lean) proves the row identity and both signs, common expansion from finitely many directional derivatives, and amplification from a positive starting vector. | Free-product factorization, the spin recursion, slopes and order comparisons. The abstract iteration uses maps on real vectors. One may clamp their inputs before evaluating outside the physical range. |
| (5), Appendix A | [Cover](CayleyInterval/Cover.lean) proves two FKG steps and the path gain. [Exhaustion](CayleyInterval/Exhaustion.lean) propagates the comparison along finite towers and takes both limits using common-ball bounds. | The spin expansions, lattice conditions, tower and path construction, ball agreement, monotonicity and the estimate (3). |
| (6) | [Stops](CayleyInterval/Stops.lean) checks the log-cosh message, its derivatives, the error propagation on finite trees of arbitrary branching, the depth remainder, stem summation and exact constant. | The graph recursion and first different return must supply the trees and StopCount. The sum of the return series and convergence of the discrepancies are hypotheses. |
| (7) | [Green](CayleyInterval/Green.lean) checks the explicit radical formula, boundedness and uniqueness under the radial recurrence at the required values of z. | Deriving the radial equations from the labelled walk counts, the alternating-toggle argument, and the encoding by four paths. |
| (8) and (9) | [Estimates](CayleyInterval/Estimates.lean) checks convolution, summability, inflation and numerical estimates for the upper half of (8) from (6), (7) and the one-string series. It proves all later overlap inequalities at starting levels 300, 344 and 408 in degrees six, four and five respectively. | Physical realization of the lower gain, the graph counts and the degree-three cycle construction for (9). |
| Selection | [Selection](CayleyInterval/Selection.lean) sums later gains, proves strict overlap, builds a limiting set and identifies the image interval. It also checks the one-sided test at the endpoints. | Monotonicity, finite-prefix control and bounds on every single change. The existence proof uses classical comparisons. The effective algorithm and decidable word problem are in the paper. |
| (1) and (2) | [Rational](CayleyInterval/Rational.lean) proves the logarithm and series formula, both margins and the tanh bound. [Crossing](CayleyInterval/Crossing.lean) and [Application](CayleyInterval/Application.lean) prove the temperature bracket and conditional crossing, including the specialization to q. | LampData packages the level sizes and order, the tree formula, locality, monotonicity and (8) for all single changes. Constructor data for the physical family are absent. |
| Minimum degree | [Application](CayleyInterval/Application.lean) checks the ceiling argument for an abstract attainable-degree predicate. | Both the physical path obstruction and the large-degree realization strip. |

The Gaussian clique calculation, the first correction to the tree expansion, the Hermite–Lindemann argument and the large-degree construction are written proofs. The earlier finite FKG module and the replay harness were adapted from the author's previous companions. This package imports no files from those manuscripts.
