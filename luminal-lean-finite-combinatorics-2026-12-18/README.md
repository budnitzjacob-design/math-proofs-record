# Luminal finite combinatorics Lean proofs

December 18, 2026

Compute sponsored by [Luminal](https://www.luminal.com/).

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/56a5b7bd310c7b184da9cc71c417fe0222884269) · [Public Lean register](https://jacobbudnitz.com/math-proof-lean.html)

Gemini authored the Lean source. OpenAI Codex checked the claim scope and replayed the sources independently. Run `sh replay.sh` in the unpacked supplement with Elan.

## Binary universal partial cycles of order eight with multiple wildcards

**Main theorem checked.** Lean 4.36.0 checks the six exact starting-at-zero linear maxima and the nonexistence of binary universal partial cycles of order eight for two through seven wildcards per window. It checks the cycle-to-linear reduction and all 246 wildcard-mask refutations.

[Manuscript](binary-upcycles-eight/binary-upcycles-eight.pdf) · [Lean supplement](binary-upcycles-eight/binary-upcycles-eight-lean-supplement-2026-12-18.zip) · [Scope and audit](binary-upcycles-eight/binary-upcycles-eight-lean-supplement-2026-12-18.txt)

## Ten lengths determine the substring compositions of a fourteen-bit word

**Main theorem checked.** Lean 4.36.0 checks the lower bound of ten observed lengths and the sufficiency and uniqueness of the two minimizing sets for fourteen-bit words. It verifies the finite certificates with reversal and complement symmetry and checks the indispensable-length lemma for general even word length.

[Manuscript](fourteen-bit-compositions/fourteen-bit-compositions.pdf) · [Lean supplement](fourteen-bit-compositions/fourteen-bit-compositions-lean-supplement-2026-12-18.zip) · [Scope and audit](fourteen-bit-compositions/fourteen-bit-compositions-lean-supplement-2026-12-18.txt)

## Four Letters Do Not Suffice for Optimal Unbordered Partial Words

**Partial Lean proof.** Lean 4.36.0 checks the color obstructions, the two explicit word witnesses, the deduction of the extremal bounds from the census, and the soundness of the small-span search checker. The complete census of span-86 supports with at most sixteen marks is supplied by the separate C++ computation.

[Manuscript](four-letters/four-letters.pdf) · [Lean supplement](four-letters/four-letters-lean-supplement-2026-12-18.zip) · [Scope and audit](four-letters/four-letters-lean-supplement-2026-12-18.txt)
