# When five-row bishop graphs need four copies

Run `sh replay.sh` here with elan, Lean 4.36.0 and Python 3.10+ with assertions enabled. No external SAT solver or mathlib is required.

* positions.py independently parses the four three-copy tables and the two-copy table, compares every pair with chess moves, checks all relative shifts needed by the four-copy construction, and tests the embedding.
* verify_b82_lrat.py checks the supplied CNF against the band order encoding and replays the RUP-only LRAT proof to contradiction. The two symmetry normalizations and the implication from a word to these clauses are justified in the article.
* FrontierComplete.lean checks the finite results, all-width upper bound and restriction, and deduces exactness from the stated band obstruction. The obstruction itself is certified externally. See the final declaration types and axiom reports in the replay.
* Four dependency modules come from the December 14 chessboard-words verification release. The present file adds exact_of_band_refutation and type checks to the supplied Lean proof.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/23cacf5adc0b7ba4ee053ab1a86b5b77c0dad8f7

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
