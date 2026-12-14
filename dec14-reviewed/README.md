# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/0eb9b5cf60e2f873fe4d45e0aa9cfdb4631ef249). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Intersection and star over finite languages

[PDF](intersection-star.pdf) · [Verification](intersection-star-verification.zip) · [Audit](intersection-star-audit.txt)

Kutrib and Wendlandt proved the normal form and unary case. Their general inclusion follows from Nagy’s Corollary 22. The constructive Lean proof and compact formulas for two published examples are the contributions assessed here.

Lean checks the normal form, regularity, submonoid argument, strict inclusion, empty alphabet and two table identities. The interpretation of the earlier tables is in prose.

## Singleton three-rainbow domination on cylinders

[PDF](rainbow-cylinders.pdf) · [Verification](rainbow-cylinders-verification.zip) · [Audit](rainbow-cylinders-audit.txt)

Earlier patterns already attain half the vertices in several even cases. The new odd-circumference formula, the four-cycle exceptions and additional even families appear to close previously open gaps.

Lean checks the two lower bounds, all odd circumferences, the stated multiples of four, the four-cycle classification, the additive two bound and the family with dimensions 4k and 10t. Literature comparisons are written.

## Rummikub with a variable number of suits

[PDF](rummikub-suits.pdf) · [Verification](rummikub-suits-verification.zip) · [Audit](rummikub-suits-audit.txt)

Earlier algorithms fixed the suit count. An exchange argument limits the suits used in runs at each rank to 18 for ordinary sets. This appears to answer the variable-suit question for explicit hands.

Lean checks the active-suit bound, score preservation and the one-rank packing criterion. The dynamic program, input encoding and polynomial runtime are written arguments.

## Two verbs suffice for syllogistic incompleteness

[PDF](two-verb-syllogistic.pdf) · [Verification](two-verb-syllogistic-verification.zip) · [Audit](two-verb-syllogistic-audit.txt)

Kruckman and Moss used arbitrarily many verbs. Iterating one of two fixed verbs gives a new bounded-premise obstruction with just two nouns. The one-verb case is separate.

Lean checks semantic consequence, the countermodels and failure of every bounded degree over two nouns and two verbs. The passage to larger vocabularies and finite rule systems is written.

## First-order limits of correspondence in Q-Theory

[PDF](q-correspondence.pdf) · [Verification](q-correspondence-verification.zip) · [Audit](q-correspondence-audit.txt)

Adjacency can be tested with successor alone and the proposed nested example can be folded from a string. A family of walls separates unrestricted correspondence under finite copying. Priority for this application remains open.

Lean checks adjacency on equivalences, folding, cut factorization, the wall boundary and the obstruction over colored orders. The representation comparison and composition arguments are written.

## A linear price of anarchy for bilateral neighbourhood equilibrium

[PDF](bilateral-star.pdf) · [Verification](bilateral-star-verification.zip) · [Audit](bilateral-star-audit.txt)

Gawendowicz and coauthors suggested sublinear growth. In a metric star even a leaf free to change several links cannot cut its cost. For sufficiently many vertices the ratio grows linearly in the integer price parameter. This appears to refute that suggestion.

Lean verifies metricity, costs, stability and the three integer cost comparisons. The price-of-anarchy interpretation uses the published upper bound and a written comparison with optimum.

## How much context does a local string map need?

[PDF](isl-windows.pdf) · [Verification](isl-windows-verification.zip) · [Audit](isl-windows-audit.txt)

The answer depends on the output type. A string-valued rule can append final output, but a single-symbol rule may need a window of width 2k minus 1. The matching delay example appears new under these conventions.

Lean checks the length obstruction, string and synchronous constructions, the length-preserving upper bound and a binary lower bound for fixed left and right radii. The comparison to Jang is in prose.

## When one side determines a bimachine output

[PDF](bimachine-licensing.pdf) · [Verification](bimachine-licensing-verification.zip) · [Audit](bimachine-licensing-audit.txt)

The literal row-or-column requirement forces one direction per input symbol. The paper separates it from simultaneous application and shows how licensing only changes restores agreement in a synchronized model. Priority for this formulation remains open.

Lean checks the table lemma, the separating maps, both synchronized implications and the sour-grapes obstruction for the stated machines. The translation to linguistic conventions is written.

## The cost of utility floors in neighbourhood games

[PDF](neighbourhood-floors.pdf) · [Verification](neighbourhood-floors-verification.zip) · [Audit](neighbourhood-floors-audit.txt)

Jung already gave the five-eighths construction and the two-site floor calculation. A triangular utility here forces a worst-case coefficient of at least one half for constant floors. The exact coefficient remains open.

Lean checks the ordered-field inequalities, conditional floor guarantee and triangular lower-bound calculation. Integral costs, the reduction for zero peaks and the limiting argument are written. Auxiliary checks outside the paper confer no priority.

## Odd paths and local moves in unary Scrabble

[PDF](unary-scrabble-wires.pdf) · [Verification](unary-scrabble-wires-verification.zip) · [Audit](unary-scrabble-wires-audit.txt)

Lampis, Mitsou and Sołtys asked whether one letter suffices for hardness. Local line tests and a conditional game equivalence leave the board construction open. No hardness or first-solution claim is made.

Lean verifies the equal-score rule, uniform odd expansion with a scaled horizon and five line tests. Seven finite boards have separate Python checks. The variable-length argument is written. No general board simulation is assumed outside the conditional result.

## A strict pure-strategy gap for a timing kernel

[PDF](timing-kernel.pdf) · [Verification](timing-kernel-verification.zip) · [Audit](timing-kernel-audit.txt)

The gap holds for every bounded choice of diagonal. The argument concerns a specified kernel. Its derivation from a full game and priority over earlier timing models remain unverified.

Lean checks only the abstract implication from separated row and column bounds to absence of a saddle. The continuous estimates, endpoint identities and example are written proofs.
