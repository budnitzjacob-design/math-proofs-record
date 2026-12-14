# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/7cd189d3412f2c12d639a153765f97e8cc4b6c9c). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Counting successors on reflexive transitive frames

[PDF](feng-s4-nonfinite.pdf) · [Verification](feng-s4-nonfinite-verification.zip) · [Audit](feng-s4-nonfinite-audit.txt)

Feng conjectured that no finite list of additional schemes suffices. The weighted frames below give a likely first proof for both frame classes. The counting language and base rules are due to Feng.

Lean checks the separating formula, local realization, nonderivability for any finite list of schemes valid on confluent frames and failure of the proposed smaller calculus.

## Program costs and finite models in dynamic logic

[PDF](npdl-exptime.pdf) · [Verification](npdl-exptime-verification.zip) · [Audit](npdl-exptime-audit.txt)

The direct closure bound appears new. The complexity class also follows by adapting earlier automata methods. We claim no priority for the class or for binary hardness.

Lean checks automaton compilation, closure size, elimination correctness and the model bound. Runtime and the reduction from ordinary dynamic logic use written arguments.

## Finite countermodels for modal Nelson logics

[PDF](nelson-modal-complexity.pdf) · [Verification](nelson-modal-complexity-verification.zip) · [Audit](nelson-modal-complexity-audit.txt)

The common finite model bound and the analysis of connected frames appear new. Exact complexity for the four remaining systems is left open.

Lean checks bounded countermodels, the reduction and correspondence lemmas. The algorithmic space accounting and complexity classifications are written arguments.

## Cut and uniform interpolants in intuitionistic epistemic logic

[PDF](pll-uip.pdf) · [Verification](pll-uip-verification.zip) · [Audit](pll-uip-audit.txt)

Li proposed the calculus and supplied the interpolation witnesses. Likely priority concerns the cut proof and the exact recovery bounds for those witnesses only.

Lean checks cut, equivalence with the Hilbert system, the two witness interpolants and strictness of the iteration hierarchy.

## Cut and evidence in Gentzen logic of proofs

[PDF](lgp-s4-semantics.pdf) · [Verification](lgp-s4-semantics-verification.zip) · [Audit](lgp-s4-semantics-audit.txt)

Wang asks for possible worlds. The obstruction for the original rules and the semantics for their cut closure appear new. The two systems have different theorems.

Lean checks the failure of modus ponens, soundness and completeness for the extended calculus, the single world construction and projection results.

## Compact coatoms in lattices of conditional logics

[PDF](cond-post-lattice.pdf) · [Verification](cond-post-lattice-verification.zip) · [Audit](cond-post-lattice-audit.txt)

The earlier coatom counts agree. Likely priority for distinguishing the extension lattices by compactness and hence proving the conjectured nonisomorphism.

Lean checks compact coatoms on the conditional side, their absence on the multimodal side and both order nonisomorphisms.

## Bisimulations for fragments of modal logic

[PDF](modal-frag-bisim.pdf) · [Verification](modal-frag-bisim-verification.zip) · [Audit](modal-frag-bisim-audit.txt)

Venema suggested combining modal moves with polymorphisms. Likely priority for the precise game and the arity separations. The algebraic decomposition principle is classical.

Lean checks invariance, the image finite converse, bounded games, arity bounds and three separation families.

## Satisfiability in dynamic logic with bounded and unbounded resources

[PDF](rb-pdl-sat.pdf) · [Verification](rb-pdl-sat-verification.zip) · [Audit](rb-pdl-sat-audit.txt)

Earlier model checking results fix the model. The four counter reduction and finite resource analysis for satisfiability appear new. The hardness example uses a trivial specification.

Lean checks the machine simulation, finite elimination and model bound, embeddings and separation witnesses. Effectivity, the machine undecidability result and runtime estimates are external to these checks.

## Boolean limits for majority logic

[PDF](majority-zero-one.pdf) · [Verification](majority-zero-one-verification.zip) · [Audit](majority-zero-one-audit.txt)

Example 42 already supplies the two letter distribution. The literal obstruction is elementary. Likely priority concerns the exponential collapse under bias, its modal consequence and the separate failure of the iterated limit prediction.

Lean uses rational probabilities and checks finite probability bounds, Boolean collapse, the guarded law and converse, and the two limiting estimates. The interpretation of the iterated limit uses the source definition in prose.

## Strong Lyndon interpolation for grammar logics

[PDF](strong-lip-grammar.pdf) · [Verification](strong-lip-grammar-verification.zip) · [Audit](strong-lip-grammar-audit.txt)

Lyon proves sufficiency without bridges. The converse under reflexivity, the nonreflexive examples and the distinction between global premises and divided premises appear new.

Lean checks bridge obstructions, the reflexive equivalence, global interpolation and the explicit systems separating conditions. The general nonreflexive classification remains open.

## Priorities in two-tiered deontic semantics

[PDF](prioritized-deontic.pdf) · [Verification](prioritized-deontic-verification.zip) · [Audit](prioritized-deontic-audit.txt)

Parent established the unprioritized connection. The prioritized correspondence under the stated conventions and the comparison with modular priorities appear new. Other priority policies remain possible.

Lean checks order properties, consequence rules, embeddings under the stated premises, the four norm separation and the exception construction.

## Relational completeness and a six-state separation for FN4

[PDF](fundamental-fn4.pdf) · [Verification](fundamental-fn4-verification.zip) · [Audit](fundamental-fn4-audit.txt)

Holliday and Massas already proved relational completeness in July. This paper supplies a Lean treatment and a six state comparison with a stronger rule. Priority for the example and formalization is unresolved.

Lean checks the canonical construction, soundness and completeness for the frame condition defined here and the finite failure of the additional case rule.

## Deep inference for announcements and action models

[PDF](deep-pal-multiagent.pdf) · [Verification](deep-pal-multiagent-verification.zip) · [Audit](deep-pal-multiagent-audit.txt)

The earlier single agent system uses a hypersequent translation. The direct construction for multiple agents and the action model calculus appear new within the stated syntax.

Lean checks soundness, completeness from truth, cut admissibility, elimination and conservativity for the defined calculi. This does not certify arbitrary extensions of the event syntax.

## No splitting algebras in the variety of Girard algebras

[PDF](girard-splittings.pdf) · [Verification](girard-splittings-verification.zip) · [Audit](girard-splittings-audit.txt)

The earlier result excludes a family of atoms. Likely priority for excluding every nontrivial algebra by a family of separating varieties. Phase spaces and filter quotients are established tools.

Lean checks the phase construction, nilpotency, quotient embedding and absence of completely join prime elements and splitting pairs.
