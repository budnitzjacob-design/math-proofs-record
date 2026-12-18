# Luminal queens and atomic-weight Lean proofs

December 18, 2026

Compute sponsored by [Luminal](https://www.luminal.com/).

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/54c0fa643aa4db42a68f833e7de11503037a0c03) · [Public Lean register](https://jacobbudnitz.com/math-proof-lean.html)

Gemini authored the Lean source. OpenAI Codex checked the claim scope and replayed the sources independently. Run `sh replay.sh` in the unpacked supplement with Elan.

## Almost-opposability and Peaceable Queens

**Main theorem checked.** Lean 4.36.0 checks the first-player wins and structural obstructions, the board-to-SAT equivalence, and the complete almost-opposability classification for even boards through 8 × 8. The general even-board conjecture and the existence of a second-player win remain open.

[Manuscript](peaceable-queens-even/peaceable-queens-even.pdf) · [Lean supplement](peaceable-queens-even/peaceable-queens-even-lean-supplement-2026-12-18.zip) · [Scope and audit](peaceable-queens-even/peaceable-queens-even-lean-supplement-2026-12-18.txt)

## Truncated support and atomic weight

**Main theorem checked.** Lean 4.36.0 checks the complete atomic-weight dichotomy for the literal normal-play games, including the minimal counterexample and the uniform outcomes for nimbers of size at least two. The transfer from the recursive companion uses a parity-dependent relabeling of the nimber.

[Manuscript](truncated-support-weights/truncated-support-weights.pdf) · [Lean supplement](truncated-support-weights/truncated-support-weights-lean-supplement-2026-12-18.zip) · [Scope and audit](truncated-support-weights/truncated-support-weights-lean-supplement-2026-12-18.txt)
