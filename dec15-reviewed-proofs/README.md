# Verification packages, December 15, 2026

Jacob Budnitz  
*In Partnership with [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/f5010c4cb31b860d87305a05d4afb6623af00172). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer and Mathlib v4.36.0 for local PAV only. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Sharp finite cutoffs for local approval voting

[PDF](local-pav-cutoff.pdf) · [Verification](local-pav-cutoff-verification.zip) · [Audit](local-pav-cutoff-audit.txt)

Peters settled the ordinary local case. The proposed new part is a sharp approximate cutoff for every integer m at least two, with a blocking election at equality.

Lean checks the affine endpoint identity, square-root comparison after substitution and boundary equality. The voting argument and construction are written proofs.

## The complexity of pre-marked forcing in bounded rounds

[PDF](premarked-rounds.pdf) · [Verification](premarked-rounds-verification.zip) · [Audit](premarked-rounds-audit.txt)

The earlier hardness and membership bounds differ. The proposed classification is W[2r]-complete for r parallel updates after initialization.

Lean checks the marking rule, selected timing implications and the untouched-copy count. The two parameterized reductions are written proofs.

## Two crossings for connected forcing on three-legged trees

[PDF](spider-crossings.pdf) · [Verification](spider-crossings-verification.zip) · [Audit](spider-crossings-audit.txt)

An earlier path and star disprove the ordered question. The new family keeps three leaves and rules out either order for every even size from ten on.

Lean checks the three coefficients and failure of both orders for the prefix counts. The correspondence with connected forcing is proved in the paper.

## Strong Seymour obstructions on twenty-one vertices

[PDF](strong-seymour-21.pdf) · [Verification](strong-seymour-21-verification.zip) · [Audit](strong-seymour-21-audit.txt)

Dzitsoev already gave a 36-vertex obstruction. This family gives 21 vertices for both oriented graphs and tournaments. Minimality and record priority remain open.

Lean checks both families and the 21-vertex instances including the tournament condition and degree bounds. The lower bound on order cites Theorem 1.5.

## Triple rendezvous on a cycle with a fixed point

[PDF](almost-circular-triples.pdf) · [Verification](almost-circular-triples-verification.zip) · [Audit](almost-circular-triples-audit.txt)

The circular estimate was known. The proposed extension gives n plus two for a cycle and one fixed point with a rank-deficit-one letter, sharp in odd orders. The general conjecture remains open.

Lean checks the upper bound, its consequence from six states on, and exact times and synchronization for the displayed families. No even-order maximum is claimed.

## Projection in a graded quantified reflection calculus

[PDF](graded-projection.pdf) · [Verification](graded-projection-verification.zip) · [Audit](graded-projection-audit.txt)

Single-modality interpolation is known. This result concerns the stated graded calculus and also projects constants and free variables. No arithmetical completeness is asserted.

Lean checks cut admissibility, projection, left uniform interpolation and split interpolation for the specified derivation system.

## Modal satisfiability with prescribed density words

[PDF](word-density.pdf) · [Verification](word-density-verification.zip) · [Audit](word-density-audit.txt)

Gasquet treats one relation. The proposed extension permits cyclic dependencies with one prescribed word per constrained label. Multiple words are outside the theorem.

Lean checks the decision equivalence and the modal K reduction. The space analysis and complexity classification use written arguments.

## Two timestamp tests for timed automata

[PDF](timed-clock-tests.pdf) · [Verification](timed-clock-tests-verification.zip) · [Audit](timed-clock-tests-audit.txt)

The unit-distance obstruction is classical. We give a formal comparison using two timestamp variables and a separate alternating one-clock test. Priority for the latter witness is unresolved.

Lean checks the forbidden-pair formula and automaton separation, both alternating and deterministic witnesses for the second test and its one-clock lower bound in the supplied time-domain interface. The real-time specialization is written.

## Distance eigenvalues of high multiplicity near minus two

[PDF](cograph-multiplicity.pdf) · [Verification](cograph-multiplicity-verification.zip) · [Audit](cograph-multiplicity-audit.txt)

The no-gap result was known. Repeated matching blocks give an explicit eigenvalue with arbitrarily high multiplicity at any prescribed precision. Priority for this extension is open.

Lean checks the two-block construction and its quadratic identities. The arbitrary number of blocks and the dimension argument are written proofs.
