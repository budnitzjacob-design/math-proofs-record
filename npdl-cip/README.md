# Craig interpolation for programs with costs

Lean checks the translations, finite cost levels, the bounded-index implication from ordinary PDL interpolation, local Beth from interpolation and the test-free reduction. The two ordinary PDL results are external inputs.

Run sh replay.sh with Lean 4.36.0 via elan. No mathlib required. Compare the output with audit.txt and types.txt. Types.lean reprints declarations using #check. The revised article governs the scope of the release.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/8c9a6c64b424f204049d8944878ac5edc5b5ee8a

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
