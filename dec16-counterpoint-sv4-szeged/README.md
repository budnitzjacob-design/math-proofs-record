# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/a3798a51a78cfaee318ca153f75a5dfa1b686e75). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Extending consonant sets under Cayley graph reflections

[PDF](cayley-counterpoint.pdf) · [Verification](cayley-counterpoint-verification.zip) · [Audit](cayley-counterpoint-audit.txt)

The source already gives the twelve-note partitions. The likely priority is for the uniform reflection classification and the fixed-point criterion for extending a prescribed consonant set. The twelve-pitch example and both partitions occur in formulas (4.3) and (4.4).

Lean checks the maximum size for an involution, the reflection parity classification and the finite boundary cases.

## Ten is the maximum length for strict variety four

[PDF](strict-variety-four.pdf) · [Verification](strict-variety-four-verification.zip) · [Audit](strict-variety-four-audit.txt)

Both ten-note examples are already listed on the wiki. Likely priority concerns the general upper bound of ten.

Lean proves the length bound for circular words on four letters with four Parikh vectors at every proper span.

## Families attaining the Szeged–Wiener lower bound

[PDF](szeged-wiener-equality.pdf) · [Verification](szeged-wiener-equality-verification.zip) · [Audit](szeged-wiener-equality-audit.txt)

Zhang and Li already give one equality example at each order. The new claims are additional equality families and a local formula for joins. Priority for the exact families is provisional. The endpoint family with one clique of size two recovers Lemma 8.

Lean checks the scalar arithmetic. The graph constructions and distance counts are written proofs.
