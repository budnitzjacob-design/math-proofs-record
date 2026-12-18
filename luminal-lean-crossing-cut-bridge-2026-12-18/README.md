# Luminal crossing-ties graph-to-cut Lean supplement

December 18, 2026

Compute sponsored by [Luminal](https://www.luminal.com/).

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/0daae548d07bfc69f4a33ec464cd81bfc5c55c2e) · [Public Lean register](https://jacobbudnitz.com/math-proof-lean.html)

Gemini authored the Lean source. OpenAI Codex checked the claim scope and replayed the sources independently. Run `sh replay.sh` in the unpacked supplement with Elan.

## The fewest crossings among shortest dependency orders

**Partial Lean proof.** Lean 4.36.0 checks the active-frontier recurrence, bounds the size of a prefix cut by the actual dependency length, and checks the complete sixteen-vertex example with exactly sixteen shortest orders of length 22, each with two crossings. Reachable-state counting, the centroid order's cost bound, and the end-to-end algorithm remain written proofs.

[Manuscript](crossing-ties/crossing-ties.pdf) · [Lean supplement](crossing-ties/crossing-ties-lean-cut-bridge-supplement-2026-12-18.zip) · [Scope and audit](crossing-ties/crossing-ties-lean-cut-bridge-supplement-2026-12-18.txt)
