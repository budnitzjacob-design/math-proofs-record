# Luminal Lean supplements · Batch 3

December 18, 2026

Compute sponsored by [Luminal](https://www.luminal.com/).

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/8a7430447896cc0f72b4a5ff39fa8aff3f3ecd4c) · [Public Lean register](https://jacobbudnitz.com/math-proof-lean.html)

Gemini authored the Lean source. OpenAI Codex checked the claim scope and replayed the sources independently. Run `sh replay.sh` in the unpacked supplement with Elan.

## Counterexamples to the Sombor coindex bound for two-trees

**Main theorem checked.** Lean 4.36.0 checks Theorem 1. It constructs the modified fan two-tree and the path square, sums their coindices over the graph nonedges, and proves the strict comparison for every n ≥ 19. The ordered-field proof uses nonnegative square roots and applies to real weights.

[Manuscript](two-tree-coindex/two-tree-coindex.pdf) · [Lean supplement](two-tree-coindex/two-tree-coindex-lean-supplement-2026-12-18.zip) · [Scope and audit](two-tree-coindex/two-tree-coindex-lean-supplement-2026-12-18.txt)

## The minimum Sombor index of a two-tree

**Main theorem checked.** Lean 4.36.0 checks Lemmas 1–3 and Theorem 4, including the sharp Sombor minimum for every two-tree of order n ≥ 6 and equality exactly for the path square up to isomorphism. The ordered-field proof uses nonnegative square roots and applies to real weights.

[Manuscript](two-tree-sombor-minimum/two-tree-sombor-minimum.pdf) · [Lean supplement](two-tree-sombor-minimum/two-tree-sombor-minimum-lean-supplement-2026-12-18.zip) · [Scope and audit](two-tree-sombor-minimum/two-tree-sombor-minimum-lean-supplement-2026-12-18.txt)

## Euler--Sombor extrema at fixed domination number

**Main theorem checked.** Lean 4.36.0 checks the domination-preserving spanning tree, the minimum reduction, the maxima and equality cases for domination numbers one and two, and the exact maximum within the split-clique family for γ ≥ 3. The ordered-field proof uses nonnegative square roots and applies to real weights.

[Manuscript](euler-sombor-domination/euler-sombor-domination.pdf) · [Lean supplement](euler-sombor-domination/euler-sombor-domination-lean-supplement-2026-12-18.zip) · [Scope and audit](euler-sombor-domination/euler-sombor-domination-lean-supplement-2026-12-18.txt)

## The fewest crossings among shortest dependency orders

**Partial Lean proof.** Lean 4.36.0 checks the active-frontier cost recurrence, lexicographic suffix comparison, cut and centroid lemmas, and the full sixteen-vertex example. The example has exactly sixteen shortest orders of length 22, all with two crossings. The manuscript supplies the end-to-end algorithm and asymptotic running-time proof in writing.

[Manuscript](crossing-ties/crossing-ties.pdf) · [Lean supplement](crossing-ties/crossing-ties-lean-supplement-2026-12-18.zip) · [Scope and audit](crossing-ties/crossing-ties-lean-supplement-2026-12-18.txt)

## A binary lower bound for global Greedy grammar compression

**Partial Lean proof.** Lean 4.36.0 checks the straight-line grammar substitution identity, validity and freezing for global Greedy steps, the factor-bound lemma, and the de Bruijn target factor count. The binary driver simulation, Leech-morphism bounds, forced phases and final asymptotic lower bound remain at written-proof scope.

[Manuscript](binary-greedy-grammar/binary-greedy-grammar.pdf) · [Lean supplement](binary-greedy-grammar/binary-greedy-grammar-lean-supplement-2026-12-18.zip) · [Scope and audit](binary-greedy-grammar/binary-greedy-grammar-lean-supplement-2026-12-18.txt)
