# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/ba0aa6ccae20e57cbc1feb0df0dc3848adc70e12). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer with uv. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## The Zero Forcing Discrepancy at Small Orders

[PDF](forcing-gap.pdf) · [Verification](forcing-gap-verification.zip) · [Audit](forcing-gap-audit.txt)

Agent29 already gave the bound at every order. McKay, Ray and Valliere supplied the equality family and the six-vertex path. This independent verification covers the missing small orders with 651 replayable contradiction certificates.

B3T1 checks fort lemmas, md_bound_from_z2_z3 under its numeric assumptions, and forcing witnesses on six and seven vertices. Python replays 651 reverse unit propagation certificates. The encoding, cited large-order results and link to the theorem are outside Lean.

## A Sharp Bound for Total Two-Coalitions

[PDF](regular-total-two.pdf) · [Verification](regular-total-two-verification.zip) · [Audit](regular-total-two-audit.txt)

Likely priority for the sharp quadratic bound and regular counterexamples to Conjecture 1. The partner groups adapt Example 3.9, and the matching method has a precedent for ordinary total coalitions. The new construction attains the bound in every regular degree from six onward.

B3T2.m_star_coalition_exists checks a partition conditional on its neighborhood data. The parity theorems compare counts with Conjecture 1. B3T2.matchingCount checks the quadratic estimate given the matching count. The matching argument and regular realization are in prose. Python builds degrees 6 through 22.

## Locating Coalitions from Paired Binary Codes

[PDF](locating-codes.pdf) · [Verification](locating-codes-verification.zip) · [Audit](locating-codes-audit.txt)

Likely priority for the paired-code family attaining both bounds for arbitrarily large locating-domination number. The same paper answers the diameter-two question by maximal extension. The counting bound and small examples were already known.

B3T3.open_problem_2_all_n_ge_3 checks existence. B3T3.gk_simultaneous_tightness constructs a partition for all k at least three. Lean also checks the order and numeric inequalities. The optimality argument, connectivity and small exceptions are in prose. Python checks codes through k equal to eight.

## Total Outer-Independent Coalitions on Trees

[PDF](outer-tree.pdf) · [Verification](outer-tree-verification.zip) · [Audit](outer-tree-audit.txt)

Likely priority for the exact tree formula using leaf neighbors and distances. The general upper bound follows from the source paper, which already evaluates complete and complete bipartite graphs. Double stars with leaves on both sides have value two.

B3T4.singleton_toi_iff_k3_or_star checks the singleton classification. Lean also checks the degree-two minimum hypothesis for the three-part construction, the bipartite construction and supportInCommonPart. The exact tree formula is proved in prose and compared with every partition of all unlabeled trees through nine vertices.

## An Endpoint Deletion Test for Singleton Edge Coalitions

[PDF](edge-residual.pdf) · [Verification](edge-residual-verification.zip) · [Audit](edge-residual-audit.txt)

The endpoint deletion test appears new. Priority for the complete bipartite counterexamples is excluded by Proposition 2.4 of the 2023 preprint. The 2026 paper also gives a singleton example in its proof of Theorem 7.1. The two unbounded families cannot fit the finite list in Theorem 6.3.

B3T5.residualCriterion proves the main equivalence. Lean also checks the two families, vertex cover and matching bounds. Disconnected components and the comparison with Figure 6 are handled in prose. Python compares both criteria on all labeled graphs with edges through six vertices.
