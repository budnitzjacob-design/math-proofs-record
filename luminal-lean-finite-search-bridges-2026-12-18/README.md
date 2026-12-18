# Luminal finite-search Lean supplements

December 18, 2026

Compute sponsored by [Luminal](https://www.luminal.com/).

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/8b1919d4d3fa031b7c25a8fb5fffeac90c574d93) · [Public Lean register](https://jacobbudnitz.com/math-proof-lean.html)

Gemini authored the Lean source. OpenAI Codex checked the claim scope and replayed the sources independently. Run `sh replay.sh` in the unpacked supplement with Elan.

## Four Letters Do Not Suffice for Optimal Unbordered Partial Words

**Partial Lean proof.** Lean 4.36.0 checks the finite coloring witnesses, the soundness of the span-86 search checker, the equivalence between the reflection-reduced and full census, and four span-86 search subtrees. The complete span-86 census remains a separate computational check.

[Manuscript](four-letters/four-letters.pdf) · [Lean supplement](four-letters/four-letters-span86-census-supplement-2026-12-18.zip) · [Scope and audit](four-letters/four-letters-span86-census-supplement-2026-12-18.txt)

## Strict-Maximum Counterexamples for Cayley Permutations

**Partial Lean proof.** Lean 4.36.0 checks the witness patterns, the block-count identities, and the exact rational separation at host lengths 24,000 and 48,000. It derives the strict comparison for counts that meet the stated ratio bounds. Establishing those bounds for the actual avoidance counts remains a written proof. At 24,000 the checked enclosures are μₗₒ > 64.7298 and vₕᵢ < 105.2472.

[Manuscript](strict-maximum-counterexamples-for-cayley-permutations/strict-maximum-counterexamples-for-cayley-permutations.pdf) · [Lean supplement](strict-maximum-counterexamples-for-cayley-permutations/strict-maximum-counterexamples-for-cayley-permutations-ratio-supplement-2026-12-18.zip) · [Scope and audit](strict-maximum-counterexamples-for-cayley-permutations/strict-maximum-counterexamples-for-cayley-permutations-ratio-supplement-2026-12-18.txt)

## The fewest crossings among shortest dependency orders

**Partial Lean proof.** Lean 4.36.0 checks the active-frontier recurrence, the prefix cut bound, and a bound of 2(w+1)²nʷ for distinct cut states allowing any ordered subset of active vertices. Lean also checks the sixteen shortest orders in the example. The sharper state bound for the full frontier, centroid order cost, and end-to-end algorithm remain at written-proof scope.

[Manuscript](crossing-ties/crossing-ties.pdf) · [Lean supplement](crossing-ties/crossing-ties-lean-state-count-supplement-2026-12-18.zip) · [Scope and audit](crossing-ties/crossing-ties-lean-state-count-supplement-2026-12-18.txt)
