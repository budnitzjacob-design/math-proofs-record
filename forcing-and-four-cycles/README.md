# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/9f62eb1b2aa5463ab7ff6d77951b7e204c237a90). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer with uv. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## A difference matrix for powers of spiders

[PDF](spider-gram.pdf) · [Verification](spider-gram-verification.zip) · [Audit](spider-gram-audit.txt)

TrureTuring proves the same nullity and forcing formula even for unequal legs. This exposition uses alternating signs and polynomial vectors. No priority claimed.

Lean checks forward differences, support within a leg and the kernel equations. Independence, the graph interpretation and the forcing bound are written arguments. Python tests 64 instances.

## Maximum nullity of powers of narrow grids

[PDF](grid-gram.pdf) · [Verification](grid-gram-verification.zip) · [Audit](grid-gram-audit.txt)

The reversed rectangle was already known. The likely first contribution is equality of maximum nullity and zero forcing for every power k at least two in widths two and three when the length exceeds k. Wider grids remain open in this analysis.

Lean checks the six seeds on the four by three square-power example, width-two support and all width-three profile pairs. Rank, the weighted construction and general forcing orders are proved in prose. Python tests finite matrices and profile pairs.

## Parallel forcing times in the six- and seven-cubes

[PDF](cube-rounds.pdf) · [Verification](cube-rounds-verification.zip) · [Audit](cube-rounds-audit.txt)

Earlier public masks give 18 and 40 rounds and the same lifting argument. These alternative certificates give 17 and 34. Neither is a record.

Lean checks both bitmask sizes, the last two iterates in each cube and the abstract copy identity. The encoding, schedule comparison and application of the known minimum size are explained in prose. Python replays both trajectories.

## A degree criterion for fragile power domination

[PDF](fragile-degree.pdf) · [Verification](fragile-degree-verification.zip) · [Audit](fragile-degree-audit.txt)

The source proves sufficiency and a restricted converse. The unrestricted converse with the stated recursion appears to be new. The change of polynomial basis is classical.

Lean checks integer coefficient recovery, the closed formula, evaluation and the equivalence for vanishing higher coefficients. The degree interpretation and graph specialization are written arguments. Python tests coefficients and graphs.

## Exact coloring times for temporal zero forcing

[PDF](temporal-times.pdf) · [Verification](temporal-times-verification.zip) · [Audit](temporal-times-audit.txt)

A prior weighted algorithm already implies tractability. Here five states distinguish exact coloring times from deadlines. No priority claimed for tractability or running time.

Lean checks trajectory equivalence and uniqueness, summary algebra and numerical state bounds. The dynamic program, its correctness and running time are written proofs. Python compares small instances with enumeration.

## A one-third lower bound for the Maker–Breaker four-cycle game

[PDF](c4-third.pdf) · [Verification](c4-third-verification.zip) · [Audit](c4-third-audit.txt)

The earlier degree strategy gives constants below 0.16. Counting available pairs by endpoint class gives one third for large boards. Likely priority concerns this quantitative guarantee. The optimal constant is unknown.

Lean proves the final uniform inequality over the rationals. SymPy checks the exact polynomial identities and minima. Real-variable concavity, strategy, counting and asymptotic estimates are proved in prose.
