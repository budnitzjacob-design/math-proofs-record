# A boundary term for Roman domination on cylinders

Lean checks the layer sum, the uniform bound, the three-layer improvement and the two-layer equality. The comparison with the rounded bound is in prose.

Extract and run sh replay.sh using elan with Lean 4.36.0. Compare output with audit.txt followed by types.txt. The file includes supporting results, whose exact statements are listed there. No external libraries needed.

Each end of a cylinder increases the weight required to defend it. A weighted sum across layers gives an extra (k + 1)m/10 at circumference m, before rounding. This appears to be the first such uniform bound. The two-layer equality was known.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/9c2e71044edea9fc6cf7dd64f7c0934fb45f55ac

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
