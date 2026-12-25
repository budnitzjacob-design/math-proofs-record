# Math proofs record

The [public manuscript archive](public-archive/README.md) mirrors 105 published PDFs and 143 linked verification packages from the December 6, 2026 proof index. The snapshot records the source commit and SHA-256 checksums. The individual proof entries and manuscripts describe the scope and publication priority of each claim.

## A Vertex Test for Optimal Disk Packings, December 22, 2026

[Manuscript and Lean proofs](polygon-vertex/) for a short-chord vertex criterion and two conditional global disk-packing results. The verification package includes the theorem audit and priority review.

## Square trisection, December 22, 2026

[Six Pieces Are Necessary for Square Trisection](square-trisection/) proves the Blanvillain–Pach lower bound. The paper, Lean sources, build logs and priority review are included.

## Erdős progress, December 19, 2026

[Results and open questions across the archive](erdos-progress-december-2026/)

- [Erdős #1183(i) · A Lower Bound for Monochromatic Sublattices](erdos-1183-sublattice-lower-bound/)
- [Erdős #734 · Translated Columns in Pairwise Balanced Designs](erdos-734-translated-column-designs/)
- [Erdős #757 · Sidon Subsets in Chains and Branches](erdos-757-sidon-chains-and-branches/)

## Standalone packages

- [Luminal zero-forcing Lean proofs](luminal-lean-zero-forcing-products-2026-12-18/README.md)

- [Luminal guarded knot Lean supplements](luminal-lean-guarded-knot-bridges-2026-12-18/README.md)

- [Luminal finite-search Lean supplements](luminal-lean-finite-search-bridges-2026-12-18/README.md)

- [Luminal Lean audit bridges](luminal-lean-audit-bridges-2026-12-18/README.md)

- [Luminal expanded knot Lean supplements](luminal-lean-knot-bridges-2026-12-18/README.md)

- [Luminal Lean coverage audit repairs](luminal-lean-coverage-audit-repairs-2026-12-18/README.md)

- [Luminal crossing-ties graph-to-cut Lean supplement](luminal-lean-crossing-cut-bridge-2026-12-18/README.md)

- [Luminal finite combinatorics Lean proofs](luminal-lean-finite-combinatorics-2026-12-18/README.md)

- [Luminal binary grammar Lean driver supplement](luminal-lean-binary-grammar-driver-2026-12-18/README.md)

- [Luminal queens and atomic-weight Lean proofs](luminal-lean-queens-and-support-2026-12-18/README.md)

- [Luminal finite-obstruction Lean proofs](luminal-lean-finite-obstructions-2026-12-18/README.md)

- [Luminal graph-index Lean supplements](luminal-lean-graph-index-supplements-2026-12-18/README.md)

- [Luminal Sierpiński Lean supplement](luminal-lean-sierpinski-supplement-2026-12-18/README.md)

- [Luminal Lean knot supplements](luminal-lean-knot-supplements-2026-12-18/README.md)

- [Luminal Lean Batch 3](luminal-lean-batch-3-2026-12-18/README.md)

- [Eight Luminal Lean supplements](luminal-lean-supplements-2026-12-18/README.md)

- [A Convexity Gap for Forbidden Boolean Posets](a-convexity-gap-for-forbidden-boolean-posets/README.md)

- [One-Leak Forcing Across Three Complete Layers](one-leak-forcing-across-three-complete-layers/README.md)

- [The Twelve-Row Qualitative Independence Core via Steiner Systems](the-twelve-row-uniform-qualitative-independence-hypergraph/README.md)

- [An Explicit 8₂₁ Knot and Arborescent Links in the Sierpiński Tetrahedron](sierpinski-tetrahedron-knots/README.md)

- [December 16 novelty and priority decisions for 15 papers, with manuscripts and verification](dec16-priority-review/README.md)

- [Social choice, networks and games — fifteen preprints, Lean audits and prior editions](social-choice-games-2026-12-16/README.md)

- [Exponential constant windows in minimum-time firing squads](firing-squad-windows/README.md)

- [Precinct size](precinct/precinct-verification.zip)
- [Domination modes](leaf-modes/leaf-modes-artifact-v1.zip)
- [Uniform linear hyperpath](hyperpath/hyperpath-verification.zip)
- [Polluted bootstrap percolation grid](polluted-grid/polluted-grid-verification.zip)
- [Odd Cartesian grids](odd-grids/odd-grids-verification.zip)

## A sharp precinct size for deletion-robust instant runoff

Registered in the local Solved ledger. The `precinct/` directory contains the manuscript PDF, TeX source and `Precinct.lean`. The Lean project uses the pinned toolchain and Mathlib manifest at the repository root.

## Deleting one leaf separates every domination mode

Registered in the local Solved ledger. The `leaf-modes/` directory contains the manuscript PDF, TeX source and complete reproducibility ZIP. The ZIP includes the Lean proof, dependencies and computational checks. Read the paper's priority discussion before citing novelty.

## Two free endpoint choices in a uniform linear hyperpath

Published preprint, [Zenodo record](https://doi.org/10.5281/zenodo.24848772). The `hyperpath/` directory contains the PDF, TeX and Lean source. The underlying numerical divisibility theorem is prior work, and priority for this explanation remains unresolved.

## A counterexample to sharpness in polluted grid bootstrap percolation

Eight blocked sites in a 7 × 7 grid force exactly 16 seeds, one more than the proposed worst-case formula predicts. The [manuscript](polluted-grid/polluted-grid.pdf) gives the seed lower bound and a table of activation times. The full counterexample is verified by `Polluted.exact_counterexample`. Priority remains unresolved.

## The skewness of odd Cartesian grids

The [manuscript](odd-grids/odd-grids.pdf) proves Conjectures 1.3 and 2.4 of Ng, Chia and Ong. Lean verifies the square-sign parity argument. The final declaration, `GridParity.exact_from_published_bounds`, assumes the planar reduction and published bounds used in the written proof. Priority for this application remains unresolved.

## Verification

Install Lean and Lake, then run `lake exe cache get` and `lake env lean` followed by a Lean file path from `precinct/`, `hyperpath/`, `polluted-grid/` or `odd-grids/`. The leaf modes ZIP contains its own full verification instructions. The PDFs present the written arguments. The source and PDF files are retained for inspection and rebuilding.

## Bridge and torch crossing times for capacities four and five

[Paper](public-archive/manuscripts/ern-sayson-bridge-torch.pdf) · [Lean and TeX with replay instructions](public-archive/manuscripts/sources/ern-sayson-bridge-torch-verification.zip) · [Theorem types and hashes](public-archive/lean-verification/ern-sayson-bridge-torch-lean-audit.txt)

[Source revision](https://github.com/budnitzjacob-design/portfolio/commit/e691992f1f26bf09e8f50b5efa0016f8fd70a890). Lean checks both optimal times and recurrences for the population ranges in Theorem 1.

## Minimax approval voting without a pure candidacy equilibrium

[Paper](mav-candidacy/mav-candidacy.pdf) · [Verification package](mav-candidacy/mav-candidacy-verification.zip) · [Hashes](mav-candidacy/SHA256SUMS). Lean checks MAV.result for both voter profiles and every committee size. The paper explains how lexicographic priority meets the comparison conditions.

## December 14 reviewed manuscripts

[Eleven papers with scope notes, checksums and verification packages](dec14-reviewed/README.md)

## December 14 logic papers

[Three papers with scope notes, checksums and verification packages](formal-suite3/README.md)

## December 14 graph papers

[Three papers with scope notes, checksums and verification packages](graph-round-two/README.md)

## December 14 domination and graph papers

[Six papers and a rook companion with scope notes, checksums and verification packages](dec14-domination/README.md)

## Guarding an edge, December 14

[Expository note with verification package](matching-cops-note/README.md)

## Timed capture, December 14

[Timed strategy with Lean verification](square-pursuit/README.md)

## Graph burning, December 14

[Three final radii and verification package](three-radii/README.md)

## Zero forcing and graph coalitions, December 14

[Five papers with verification packages](forcing-and-coalitions/README.md)

## Four radii in graph burning, December 14

[Spanning trees and the four-radius bound with verification](four-radii/README.md)

## Taiwanese Mahjong, December 14

[Full-sided waits in generalized Taiwanese Mahjong with verification](mahjong/README.md)

## Forcing, domination and the four-cycle game, December 14

[Six papers with verification packages](forcing-and-four-cycles/README.md)

## December 14 logic papers

[Fourteen papers with scope notes, checksums and verification packages](logic-dec14-fourteen/README.md)

## December 15 compression papers

[Two papers with scope notes, checksums and verification packages](compression-dec15/README.md)

## Quantitative linguistics, December 15

[Four papers with verification packages](dependency-orders/README.md)

## Voting, forcing, graphs, automata and logic, December 15

[Nine papers with verification packages](dec15-reviewed-proofs/README.md)

## Word representations of king and toroidal graphs, December 15

[Two papers with verification packages](king-and-torus/README.md)

## Sharp envy bounds for cyclic partition matroids, December 16

[Manuscript and verification](matroid-envy/README.md)

## The semi-perfect threshold in the repeated prisoner’s dilemma, December 16

[Manuscript and verification](state-cost/README.md)

## Two forbidden patterns in bounded confidence dynamics, December 16

[Manuscript and verification](cluster-patterns/README.md)

## Approximation bounds for distributed proportionate flow shops, December 16

[Manuscript and verification](flow-shop-bounds/README.md)

## Dichromatic growth for arbitrary local transitivity sequences, December 16

[Manuscript and verification](mixed-steps/README.md)

## A linear threshold for exact metric distortion in top-k voting, December 16

[Manuscript and verification](top-k-threshold/README.md)

## Peak inventory and the number of maximizing epochs, December 16

[Manuscript and verification](peak-inventory/README.md)

## Convergence and cycles in ordinal opinion dynamics, December 16

[Manuscript and verification](ordinal-masks/README.md)

## Support languages of probabilistic tier grammars, December 16

[Manuscript and verification](tier-support/README.md)

## Tight examples for sequential greedy drone coverage, December 16

[Manuscript and verification](greedy-coverage/README.md)

## Enum-MB scheduling bounds, December 16

[One paper with verification packages](enum-mb/README.md)

## Rhythm and game proofs, December 16

[Three papers with verification packages](dec16-rhythm-and-games/README.md)

## Counterpoint, strict variety and Szeged–Wiener proofs, December 16

[Three papers with verification packages](dec16-counterpoint-sv4-szeged/README.md)

## Stable outcomes for proportional contracts, December 16

[One paper with verification packages](proportional-contracts/README.md)

## Full option sets in half-electorate voting, December 16

[One paper with verification packages](half-electorate-options/README.md)

## Aperiodicity of infinite tempo canons, December 16

[One paper with verification packages](tempo-canon-aperiodicity/README.md)

## Turn sums in universal Borda drafts, December 16

[Manuscript and verification](borda-drafts/README.md)

## Full participation in Bakers and Millers games, December 16

[One paper with verification packages](bakers-millers-full-participation/README.md)

## Sombor coindex, dichotomy counts, and enharmonic reflection, December 16

[Three papers with verification packages](dec16-sombor-dichotomy-enharmonic/README.md)

## Choice, balanced words and graphs, December 16

[Six papers with verification packages](dec16-six-manuscripts/README.md)

## Two Sombor indices at fixed cyclomatic number, December 16

[Manuscript and verification](sombor-cut/README.md)

## Trichords, voice leading, paving and extremal graphs, December 16

[Five papers with verification packages](dec16-five-proofs/README.md)

## Graph invariants, chessboards and formal languages, December 16

[Nine manuscripts and verification packages](dec16-graphs-and-languages/README.md)

## Static information pricing and robust appointment scheduling, December 16

[Manuscripts and verification](pricing-and-scheduling/README.md)

## Graph and language priority review, December 16

[Fourteen assessments and independent finite checks](dec16-priority-comparison/README.md)

- [Joós’s Crosspolytope Covering Conjecture](joos-crosspolytope-covering-conjecture/)

- [Leaky Forcing in Direct Products with the Paw](leaky-forcing-in-direct-products-with-the-paw/)

- [Monotonicity of a Normalized Binomial Tail](monotonicity-of-a-normalized-binomial-tail/)

- [An IO-Graph That Is Not 5-Coupled-Choosable](an-io-graph-that-is-not-5-coupled-choosable/)

- [Thresholds for a Modular Intersection Bound](thresholds-for-a-modular-intersection-bound/)

- [A Tight Bound for Three-Item Max–Min Bin Packing](a-tight-bound-for-three-item-max-min-bin-packing/)

- [Three Rounds of Fair Division](three-rounds-of-fair-division/)

- [Perfect Domination and Packing on Narrow Knight Boards](perfect-domination-and-packing-on-narrow-knight-boards/)

- [Small Move Lists and Large Automata for Word Subtraction](small-move-lists-and-large-automata-for-word-subtraction/)

- [Nonvanishing at a Harmonic Center of a Simple Quadrilateral](nonvanishing-at-a-harmonic-center/)

- [One-Round Forcing on Crown Blow-Ups](one-round-forcing-on-crown-blow-ups/)

- [Recognizing Resolutions of Finite Convex Geometries](recognizing-resolutions-of-finite-convex-geometries/)



- [A One-Vertex Extension Obstruction in the Erdős Degree Game](one-vertex-extension-obstruction-erdos-degree-game/)

- [Central Intervals in Repeated Sums of Cantor Sets](central-intervals-in-repeated-sums-of-cantor-sets/)

- [Digit Tiles with Boundary Dimension Approaching One in Every Base](digit-tile-boundary-dimensions-in-fixed-bases/)

- [An Auction Without a Convex Potential](an-auction-without-a-convex-potential/)

- [Five Integers with Four Common Factor Differences](erdos-885-five-integers-four-factor-differences/)

- [Six Primitive Weird Numbers from a Divisor-Sum Gap](erdos-470-primitive-weird-divisor-sum-intervals/)

- [Least-Squares Sign Approximation with Two Matrix Products](least-squares-sign-approximation/)

- [Degree-Diameter Bounds from Non-Abelian Semidirect-Product Cayley Graphs](degree-diameter-nonabelian-cayley/)

- [Covering Array Upper Bounds via Cliff Extension and Kernel-Checked Certificates](covering-arrays-cliff-extensions/)
