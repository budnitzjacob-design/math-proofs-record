# Luminal zero-forcing Lean proofs

December 18, 2026

Compute sponsored by [Luminal](https://www.luminal.com/).

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/e085d771e43e297c50c4b264c628afd01da9880e) · [Public Lean register](https://jacobbudnitz.com/math-proof-lean.html)

Gemini authored the Lean source. OpenAI Codex checked the claim scope and replayed the sources independently. Run `sh replay.sh` in the unpacked supplement with Elan.

## One-Leak Forcing Across Three Complete Layers

**Main theorem checked.** Lean 4.36.0 checks Theorem 1 for the Cartesian product Kₙ □ P₃. It proves the ordinary value n, the one-leaky value n+2 for every n ≥ 3, and the sharpness controls with two vertices per layer or two layers.

[Manuscript](one-leak-forcing-across-three-complete-layers/one-leak-forcing-across-three-complete-layers.pdf) · [Lean supplement](one-leak-forcing-across-three-complete-layers/one-leak-forcing-across-three-complete-layers-lean-supplement-2026-12-18.zip) · [Scope and audit](one-leak-forcing-across-three-complete-layers/one-leak-forcing-across-three-complete-layers-lean-supplement-2026-12-18.txt)

## Two Leaks Defeat Minimum Zero Forcing in Complete Graph–Path Products

**Main theorem checked.** Lean 4.36.0 checks Theorem 1 for the direct product Kₙ × Pₜ, n,t ≥ 2. It proves the ordinary values according to the parity of t, strict increase under two leaks, and a two-leak obstruction for every minimum seed set.

[Manuscript](two-leaks-in-complete-graph-path-products/two-leaks-in-complete-graph-path-products.pdf) · [Lean supplement](two-leaks-in-complete-graph-path-products/two-leaks-in-complete-graph-path-products-lean-supplement-2026-12-18.zip) · [Scope and audit](two-leaks-in-complete-graph-path-products/two-leaks-in-complete-graph-path-products-lean-supplement-2026-12-18.txt)

## Leaky Forcing in Direct Products with the Paw

**Main theorem checked.** Lean 4.36.0 checks Theorem 1 for the direct product with the paw, including the exact ordinary and one-leaky values at n = 3 and 4 and 4n−8 for both at n ≥ 5. It also checks the odd-cycle direct-product inequality at every leak level, with strict inequality at one leak.

[Manuscript](leaky-forcing-in-direct-products-with-the-paw/leaky-forcing-in-direct-products-with-the-paw.pdf) · [Lean supplement](leaky-forcing-in-direct-products-with-the-paw/leaky-forcing-in-direct-products-with-the-paw-lean-supplement-2026-12-18.zip) · [Scope and audit](leaky-forcing-in-direct-products-with-the-paw/leaky-forcing-in-direct-products-with-the-paw-lean-supplement-2026-12-18.txt)
