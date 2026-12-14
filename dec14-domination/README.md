# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/4dd007e6098a6ba835d801f9d80435e7a57c11e7). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. The Sierpiński package also uses uv for OR-Tools. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Limited Domination in Sierpiński Graphs by Two-Level Blocks

[PDF](sierpinski-limited.pdf) · [Verification](sierpinski-limited-verification.zip) · [Audit](sierpinski-limited-audit.txt)

Trureturing already proved the formula. This exposition allows empty base cliques and counts two levels together.

One- and two-level lower bounds, domination, external edges and row counts are checked. Summation over prefixes is in prose.

## A Local Overlap Bound for Exact-Distance Three on Grids

[PDF](grid-three-overlap.pdf) · [Verification](grid-three-overlap-verification.zip) · [Audit](grid-three-overlap-audit.txt)

The earlier Sniper proof gives the stronger exact density 2/23. This note verifies a simpler one-step lower bound of 4/47.

Geometry, conditional transfer bounds and the periodic residue test are checked. Donor conditions use Python enumeration. Periodization is in prose.

## Signed Total Roman Domatic Numbers of Complete Multipartite Graphs with Even Parts

[PDF](even-roman-domatic.pdf) · [Verification](even-roman-domatic-verification.zip) · [Audit](even-roman-domatic-audit.txt)

Likely priority for the exact all-even case of Problem 2. Two cyclic constructions reach the smaller of the minimum degree and half the order, except on the six-vertex graph with three equal parts. Mixed parities remain outside the result.

The half-order bound, six-vertex exception, two balanced arrays and padding sums are checked. Distinctness, assembly and the degree bound are in prose.

## Two Layers and Binary Trees in Balanced Domination

[PDF](balanced-layer-pair.pdf) · [Verification](balanced-layer-pair-verification.zip) · [Audit](balanced-layer-pair-audit.txt)

Earlier Sniper results already separate layer data and give a tree algorithm. These examples use two layers of sizes eight and six. The six-vertex tree is covered by the original Theorem 4.

The two finite graphs, kernel identities, six-vertex witness and path-block balance equations are checked. Optimality, enumeration and the tree recurrence use prose or Python.

## Strong Domination Stability for Equal Parts

[PDF](strong-stability-parts.pdf) · [Verification](strong-stability-parts-verification.zip) · [Audit](strong-stability-parts-audit.txt)

Sniper already gives the general multipartite formula. This note explains why deleting one vertex fails to change the number when every part has size three.

Lean checks degree and domination lemmas, selected deletion cases and the universal-vertex arguments. The complete deletion count is in prose.

## Capture in Graphs of Girth at Least Five with No Long Induced Path

[PDF](girth-five-pursuit.pdf) · [Verification](girth-five-pursuit-verification.zip) · [Audit](girth-five-pursuit-audit.txt)

Likely priority for the joint bound of k minus three cops and k minus two cop turns from a common start in connected induced-path-free graphs of girth at least five. Here the forbidden path has k vertices. Five-cycles are allowed.

Lean checks isolation and the final move assuming the path cutoff and common-neighbor condition. The path strategy, turn count and sharpness argument are in prose.

## Cutpoints in Three-Row Rook Representations

[PDF](rook-cutpoints.pdf) · [Verification](rook-cutpoints-verification.zip) · [Audit](rook-cutpoints-audit.txt)

Companion proof of the previously published three-row result. No additional priority claimed.

Lean checks the shifted word, three-copy exclusion and four-copy existence. The monotonicity step is in prose. The 40-board Python comparison is supplementary.
