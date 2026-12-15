# Verification packages, December 15, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/3ce4ba4dd205292e29de00ea7f698cc07f2ad4ea). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and follow its README with Lean 4.36.0, the specified Mathlib revision and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Three greedy merges in byte-pair encoding

[PDF](bpe-three-merges.pdf) · [Verification](bpe-three-merges-verification.zip) · [Audit](bpe-three-merges-audit.txt)

Greedy saves at least 7/12 of the best possible token savings in three merges when ranked by replacements. Baliga, Xie and Byju gave the matching example and a lower bound of 13/27. Likely priority for the matching lower bound. Priority for the general fixed-budget procedure is unresolved.

Lean checks integer telescoping under edge and price assumptions. Independent Python certificates cover 136,005 patterns and 56,574,729 transitions. The reduction, weighted argument, sharpness and fixed-budget procedure are proved in writing.

## A binary lower bound for global Greedy grammar compression

[PDF](binary-greedy-grammar.pdf) · [Verification](binary-greedy-grammar-verification.zip) · [Audit](binary-greedy-grammar-audit.txt)

Hucke proved a growing loss for global Greedy with a growing alphabet. The same order of loss occurs with only two letters, for every way of breaking ties. Likely priority concerns the binary extension. The rate and the target construction are due to Hucke.

Lean checks the unary driver comparison and two numerical margins. The binary encoding, shared marker invariant, forced substitutions and asymptotic conclusion are proved in writing using the cited factor lemmas.

In Partnership with [Luminal](https://www.luminal.com/)

[Original editions before the byline revision](https://github.com/budnitzjacob-design/math-proofs-record/tree/bc5b6b72a81999d6336a40172276f1d69b86e96e/compression-dec15).

[Previous editions before the spacing revision](https://github.com/budnitzjacob-design/math-proofs-record/tree/83ee188fbd1b19c20c2a333b51360bbf0f154c77/compression-dec15).
