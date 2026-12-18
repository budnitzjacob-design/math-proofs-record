# Luminal finite-obstruction Lean proofs

December 18, 2026

Compute sponsored by [Luminal](https://www.luminal.com/).

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/d6e89e7f27481cd200b47887b0e8506f80cd8f14) · [Public Lean register](https://jacobbudnitz.com/math-proof-lean.html)

Gemini authored the Lean source. OpenAI Codex checked the claim scope and replayed the sources independently. Run `sh replay.sh` in the unpacked supplement with Elan.

## An Eight-Vertex Obstruction to Conflict-Free Choosability

**Main theorem checked.** Lean 4.36.0 checks the main theorem on the eight-vertex subdivision of K₄. It verifies connectivity after every single-vertex deletion, the exact degree-plus-one list sizes, and the impossibility of a proper open-neighborhood conflict-free coloring from those lists.

[Manuscript](an-eight-vertex-obstruction-to-conflict-free-choosability/an-eight-vertex-obstruction-to-conflict-free-choosability.pdf) · [Lean supplement](an-eight-vertex-obstruction-to-conflict-free-choosability/an-eight-vertex-obstruction-to-conflict-free-choosability-lean-supplement-2026-12-18.zip) · [Scope and audit](an-eight-vertex-obstruction-to-conflict-free-choosability/an-eight-vertex-obstruction-to-conflict-free-choosability-lean-supplement-2026-12-18.txt)

## An IO-Graph That Is Not 5-Coupled-Choosable

**Partial Lean proof.** Lean 4.36.0 checks the wheel obstruction, all twenty ordered boundary-color pairs, the transfer of lists and conflicts to the glued model, and noncolorability of that model. The manuscript and its Python certificate supply the plane embedding and the outerplane skeleton with independent interior vertices.

[Manuscript](an-io-graph-that-is-not-5-coupled-choosable/an-io-graph-that-is-not-5-coupled-choosable.pdf) · [Lean supplement](an-io-graph-that-is-not-5-coupled-choosable/an-io-graph-that-is-not-5-coupled-choosable-lean-supplement-2026-12-18.zip) · [Scope and audit](an-io-graph-that-is-not-5-coupled-choosable/an-io-graph-that-is-not-5-coupled-choosable-lean-supplement-2026-12-18.txt)

## Strict-Maximum Counterexamples for Cayley Permutations

**Partial Lean proof.** Lean 4.36.0 checks the two length-sixteen patterns, the Stirling-number identities for the block-count formulas, and exact rational separation at host lengths 24,000 and 48,000. The analytic and probability bounds connecting those expressions to avoidance counts remain written proofs. At 24,000 the exact arithmetic supports μₗₒ > 64.7298 and vₕᵢ < 105.2472, with the strict separation shown in the theorem.

[Manuscript](strict-maximum-counterexamples-for-cayley-permutations/strict-maximum-counterexamples-for-cayley-permutations.pdf) · [Lean supplement](strict-maximum-counterexamples-for-cayley-permutations/strict-maximum-counterexamples-for-cayley-permutations-lean-supplement-2026-12-18.zip) · [Scope and audit](strict-maximum-counterexamples-for-cayley-permutations/strict-maximum-counterexamples-for-cayley-permutations-lean-supplement-2026-12-18.txt)
