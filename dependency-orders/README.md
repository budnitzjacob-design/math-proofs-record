# Verification packages, December 15, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/3ce4ba4dd205292e29de00ea7f698cc07f2ad4ea). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer and Mathlib v4.36.0. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## The sharp lower bound for syntactic dependency optimality

[PDF](dependency-floor.pdf) · [Verification](dependency-floor-verification.zip) · [Audit](dependency-floor-audit.txt)

The authors checked sizes through 24 and conjectured a lower limit of −2. One bistar dominates both length extrema of any given tree. This proves the limit and identifies a worst tree at every size. Likely priority for the general proof, not the conjecture or the examples.

Lean checks the rectangle and cell bounds, the excess sum, the two parity estimates, the hub displacement inequality and score algebra under explicit hypotheses. The graph constructions, shape identities and the application of known bistar formulas are written proofs. Python checks partitions through 45 and bistar choices through 500.

## Trees with the smallest maximum noncrossing dependency length

[PDF](planar-minimax.pdf) · [Verification](planar-minimax-verification.zip) · [Audit](planar-minimax-audit.txt)

Earlier work maximizes length on one tree and tabulates planar minima through 20 vertices. The new recurrence finds both rooted and unrooted minima and describes every minimizing shape. Likely priority for the polynomial construction over all sizes.

Lean checks the arithmetic of rerooting, maximization over branch gains and dominance of partial scores. The graph interpretation, exhaustive construction and polynomial bound are written proofs. Python checks small orders independently and reproduces Table 5.1.

## The fewest crossings among shortest dependency orders

[PDF](crossing-ties.pdf) · [Verification](crossing-ties-verification.zip) · [Audit](crossing-ties-audit.txt)

A known tree has shortest orders with crossings. All 16 shortest orders of that tree have exactly two. The contribution is an exact algorithm for arbitrary trees with a subexponential bound at bounded degree. Priority for the algorithm remains uncertain.

Lean checks deletion of inactive vertices from the crossing sum, the single-pass counting identity and a numerical implication. The crossing interpretation, optimization and complexity argument are written proofs. A separate subset calculation checks all shortest orders of the published example.

## A midpoint obstruction for quasistar dependency costs

[PDF](quasistar-cost.pdf) · [Verification](quasistar-cost-verification.zip) · [Audit](quasistar-cost-audit.txt)

The source already plots the relevant twelve-word orders. The counterexample disproves joint convexity for both costs and extends to every size from seven on for any strictly increasing cost. Likely priority for the refutation and general argument.

Lean verifies the main theorem for the stated three-coordinate formula on distinct positions, including the strict neighborhood test and both cost functions. The graph interpretation is explained in prose and checked by direct edge sums for seven and twelve vertices.

In Partnership with [Luminal](https://www.luminal.com/)

[Original editions before the byline revision](https://github.com/budnitzjacob-design/math-proofs-record/tree/bc5b6b72a81999d6336a40172276f1d69b86e96e/dependency-orders).

[Previous editions before the spacing revision](https://github.com/budnitzjacob-design/math-proofs-record/tree/83ee188fbd1b19c20c2a333b51360bbf0f154c77/dependency-orders).
