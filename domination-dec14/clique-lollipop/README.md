# Limited domination of a clique times a lollipop

Lean checks both factor minima, the product construction and deficit, and the 32-vertex witness. The comparison with the earlier family is in prose.

Extract and run sh replay.sh using elan with Lean 4.36.0. Compare output with audit.txt followed by types.txt. The file includes supporting results, whose exact statements are listed there. No external libraries needed.

Tepeh’s equality already has counterexamples with an unbounded gap. Here one factor can be complete. The construction gives 23 selected vertices against a prediction of 24 on just 32 vertices. This smaller family appears distinct. Global minimality is unknown.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/9c2e71044edea9fc6cf7dd64f7c0934fb45f55ac

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
