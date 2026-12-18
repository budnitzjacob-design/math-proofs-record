# Luminal Lean supplements · December 18, 2026

Compute sponsored by [Luminal](https://www.luminal.com/).

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/195fd999d14a5890bbc6c77f95bd1ea4d26bd1b6) · [Public Lean register](https://jacobbudnitz.com/math-proof-lean.html)

Gemini authored the Lean supplements. OpenAI Codex compared the declarations against the published manuscripts and independently replayed the exact distributed sources on Apple Silicon.

Unpack the supplement for the relevant proof and run `sh replay.sh` with Elan and Lean 4.36.0. The audit gives declaration types, axiom output, and hashes for the corresponding manuscript and ZIP.

## No universal partial cycle of order five on five symbols

[Manuscript](five-symbol-upcycles/five-symbol-upcycles.pdf) · [Lean supplement](five-symbol-upcycles/five-symbol-upcycles-lean-supplement-2026-12-18.zip) · [Scope and audit](five-symbol-upcycles/five-symbol-upcycles-lean-supplement-2026-12-18.txt)

Lean 4.36.0 checks Theorem 1 and Corollary 2. It rules out the exact cover with literal predecessor and successor overlaps and rules out the cyclic (5,5,1) object. The seven finite refutations are kernel checked.

## Turn sums in universal Borda drafts

[Manuscript](borda-drafts/borda-drafts.pdf) · [Lean supplement](borda-drafts/borda-drafts-lean-supplement-2026-12-18.zip) · [Scope and audit](borda-drafts/borda-drafts-lean-supplement-2026-12-18.txt)

Lean 4.36.0 checks both turn-sum characterizations and the exact counts of labelled universal drafts at lengths 2n and 2n−1 for n ≥ 3. It also checks the two example words.

## A smaller sabotage bound for complete bipartite graphs

[Manuscript](bipartite-sabotage/bipartite-sabotage.pdf) · [Lean supplement](bipartite-sabotage/bipartite-sabotage-lean-supplement-2026-12-18.zip) · [Scope and audit](bipartite-sabotage/bipartite-sabotage-lean-supplement-2026-12-18.txt)

Lean 4.36.0 checks the upper bound under mandatory edge deletion, the strict improvement in Corollary 2, and the eight bounds in Table 1. The coupling preserves Runner's walk while Blocker deletes an available edge on each applicable turn.

## Small divisors on Ferrers rook graphs

[Manuscript](ferrers-rook-divisors/ferrers-rook-divisors.pdf) · [Lean supplement](ferrers-rook-divisors/ferrers-rook-divisors-lean-supplement-2026-12-18.zip) · [Scope and audit](ferrers-rook-divisors/ferrers-rook-divisors-lean-supplement-2026-12-18.txt)

Lean 4.36.0 checks the Ferrers rook graph's divisorial gonality upper bound, the conjectured minimum, and the eight-cell counterexample. The formalization checks Laplacian chip-firing equivalence, the unbounded gap, and the ratio estimate by clearing denominators.

## Losing Positions in Global Mem

[Manuscript](losing-positions-in-global-mem/losing-positions-in-global-mem.pdf) · [Lean supplement](losing-positions-in-global-mem/losing-positions-in-global-mem-lean-supplement-2026-12-18.zip) · [Scope and audit](losing-positions-in-global-mem/losing-positions-in-global-mem-lean-supplement-2026-12-18.txt)

Lean 4.36.0 checks the normal-play losing-position characterization for arbitrary finite heap lists with shared memory, and the terminal-position characterization for the strict-increase rule.

## What finite Boolean observations can decide

[Manuscript](finite-observation/finite-observation.pdf) · [Lean supplement](finite-observation/finite-observation-lean-supplement-2026-12-18.zip) · [Scope and audit](finite-observation/finite-observation-lean-supplement-2026-12-18.txt)

Lean 4.36.0 checks finite observability and both bounds for the minimum number of unrestricted Boolean coordinates, using the realized membership patterns. It also checks the bounded-automaton construction and the unary obstruction.

## Distance eigenvalues of high multiplicity near minus two

[Manuscript](cograph-multiplicity/cograph-multiplicity.pdf) · [Lean supplement](cograph-multiplicity/cograph-multiplicity-lean-supplement-2026-12-18.zip) · [Scope and audit](cograph-multiplicity/cograph-multiplicity-lean-supplement-2026-12-18.txt)

Lean 4.36.0 checks the distance eigenvalue, t−1 independent eigenvectors, and the strict gap estimate over an ordered field containing the positive square root. The package constructs the concrete quadratic-field instance and checks the two-block boundary case.

## Two crossings for connected forcing on three-legged trees

[Manuscript](spider-crossings/spider-crossings.pdf) · [Lean supplement](spider-crossings/spider-crossings-lean-supplement-2026-12-18.zip) · [Scope and audit](spider-crossings/spider-crossings-lean-supplement-2026-12-18.txt)

Lean 4.36.0 checks sequential connected zero forcing on the two spiders, the three signed differences, and the failure of both single-crossing orders. It proves equivalence with simultaneous forcing and derives the four-vertex path counts from its adjacency.
