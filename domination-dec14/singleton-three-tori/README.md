# Singleton rainbow domination on three-row tori

Lean checks the nine-column optimum, two periodic constructions and the endpoint contradiction given the row and color recurrences. The general strip reduction and construction are written proofs. The unrestricted optimum is cited.

Extract and run sh replay.sh using elan with Lean 4.36.0. Compare output with audit.txt followed by types.txt. The file includes supporting results, whose exact statements are listed there. No external libraries needed.

For lengths 9, 15, 21 and every subsequent length six apart, forbidding two colors at one vertex costs exactly one extra light. This appears to be the first exact singleton formula for this family. A different periodic bound already follows from the 2014 construction.

Optional python3 control.py checks the first 100 constructions and bounded column transfers at lengths 3, 9, 15, 21 and 27. The proof in the paper does not rely on the computation.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/9c2e71044edea9fc6cf7dd64f7c0934fb45f55ac

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
