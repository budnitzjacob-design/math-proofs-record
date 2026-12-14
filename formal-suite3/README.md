# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/622a2a418267140e9c52bc5965683cc850605586). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Replacing Composition and Preserving Introspection in Dynamic Epistemic Logic

[PDF](del-contraction.pdf) · [Verification](del-contraction-verification.zip) · [Audit](del-contraction-audit.txt)

Belardinelli and Zhang use composition in Theorem 7.7. Likely priority for the replacement proof and the uniform frame tests for positive and negative introspection. Fixed preconditions can hide forbidden paths. The announcement examples give partial results.

Soundness, reduction, incompleteness without both rules, frame tests and selected announcement results. Completeness and derivation of A6 assume static completeness.

## A Four-Pattern Proof of Undefinability in Convex Team Logics

[PDF](convex-team-def.pdf) · [Verification](convex-team-def-verification.zip) · [Audit](convex-team-def-audit.txt)

Zixuan He already gave both negative answers to Problem 4. This proof uses separate coordinate tests and a three-versus-four pattern comparison. No priority claimed for the separation or its formalization.

Both local undefinability results and invariance for the encoded contexts. The reverse separation uses the original syntactic restrictions.

## Terminating Nested Proof Search for Positive Basic Relevant Logic

[PDF](weak-relevant-term.pdf) · [Verification](weak-relevant-term-verification.zip) · [Audit](weak-relevant-term-audit.txt)

Likely priority for terminating search with derivation extraction for the binary-block calculus of De Martin Polo and Gao. Viganò already achieved the same space bound for the logic using a different calculus.

Boolean acceptance, single-output derivability and validity are equivalent. Occurrence counts and descent are checked. The space analysis is informal.
