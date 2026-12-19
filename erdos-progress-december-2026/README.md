# Erdős progress, December 19, 2026

[Website overview](https://jacobbudnitz.com/mathematics/#note-erdos-progress-december) · [Proof archive](https://jacobbudnitz.com/mathematics/)

What can a finite computation prove about arbitrarily large sets? In these three papers the answer depends on how the small pieces fit together. The first gives a bound for every colouring. The other two restrict the constructions that might answer an open question.

## A guarantee for every colouring

In #1183(i), colour all subsets of an n-element set red or blue. How large a single-colour family closed under union and intersection must appear? A test of 1,041,782 terminal colour patterns on ranks through 89 gives at least 9n/14 − O(1) sets. Ramsey thinning lets us repeat the test on successive intervals and join the families. Whether the guarantee grows faster than linearly is open. The updated paper also shows that any linear obstruction must suppress long monochromatic progressions in its limiting rank patterns.

[Manuscript and verification files](../erdos-1183-sublattice-lower-bound/)

## How far translated columns can go

In #734, each pair of points must occur in exactly one block. Can we keep the number of blocks of each size small? Our sixteen-point example has twelve of each size from two to four. But at the corresponding 3q cap on q² points, translated columns must differ from any q reference functions on at least a third of their entries in the limit. For quadratic graphs over odd fields of order q ≥ 25, some size occurs at least 5q times. If that cap is attained, the largest graph covers at most 11/12 of the rows up to a vanishing error. Other construction methods remain possible.

[Manuscript and verification files](../erdos-734-translated-column-designs/)

## When varying the blocks cannot help

In #757, every four points on the line must determine at least five distances. We want many points with distinct pair sums, including doubles. An earlier eleven-point chain approaches a fraction of 5/9. Varying the blocks from three to thirteen points cannot beat that fraction when neighbours join along pairs as specified and every progression stays inside a block. The bound is stronger for thirteen-point blocks. The same paper treats other overlaps, small branching examples and two finite tests of a possible reduction. The best fraction for arbitrary sets is still unknown.

[Manuscript and verification files](../erdos-757-sidon-chains-and-branches/)

## Other results in the archive

A similar distinction appears in the earlier papers. For #272 a small deficit from the maximum forces a family close to the extremal example. For #778(ii) the strategy covers all board sizes from four onward. For #778(iii) a single added vertex changes the winner in certain late positions, leaving the opening position unresolved.

The arithmetic papers show where a concrete example stops. The six prime intervals in #470 yield primitive weird numbers but leave infinitude open. In #885, five integers share four factor differences and no sixth shares those four. The five-difference question remains. In #954 two tests constrain Rosen’s sequence, but whether it violates either test is unknown. The dihedral graph paper likewise proves a restricted case of the Erdős–Gallai question.

- [#272 · Stability](https://jacobbudnitz.com/mathematics/erdos-272-stability/)
- [#778(ii) · Clique game](https://jacobbudnitz.com/mathematics/erdos-778-ii/)
- [#778(iii) · Degree game](https://jacobbudnitz.com/mathematics/one-vertex-extension-obstruction-erdos-degree-game/)
- [#470 · Weird numbers](https://jacobbudnitz.com/mathematics/erdos-470-primitive-weird-divisor-sum-intervals/)
- [#885 · Factor differences](https://jacobbudnitz.com/mathematics/erdos-885-five-integers-four-factor-differences/)
- [#954 · Rosen’s sequence](https://jacobbudnitz.com/mathematics/erdos-954/)
- [Erdős–Gallai · Dihedral graphs](https://jacobbudnitz.com/mathematics/dihedral-edge-cases/)

## What the priority labels cover

The papers on #734 and #1183(i) first appeared on December 18 and were expanded on December 19. Their priority assessments concern the entry-disagreement bound and the 9n/14 coefficient, respectively. The mixed chain estimate in #757 has a novelty assessment with priority open.
