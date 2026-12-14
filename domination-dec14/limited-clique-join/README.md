# Removing universal vertices in limited domination

Lean checks the one-vertex reduction, its iteration for a clique and the degree upper bound. The equality reformulation and examples are written deductions.

Extract and run sh replay.sh using elan with Lean 4.36.0. Compare output with audit.txt followed by types.txt. The file includes supporting results, whose exact statements are listed there. No external libraries needed.

A clique of universal vertices can be removed one vertex at a time, lowering the allowance by one each time. This gives a short reduction for joins. Zixuan He already gives a general test, and the leaf case is known. Separate priority for this reduction remains uncertain.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/9c2e71044edea9fc6cf7dd64f7c0934fb45f55ac

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
