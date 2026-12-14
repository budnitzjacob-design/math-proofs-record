# Verification packages, December 14, 2026

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/d20462ddff6651dad596de8a075042f06ca0a4f4). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Cube Completion and Eternal Domination by Three Guards

[PDF](eternal-triples.pdf) · [Verification](eternal-triples-verification.zip) · [Audit](eternal-triples-audit.txt)

Likely priority for the diamond-free equivalence between cube completion and closure of all dominating triples. The earlier Lean proof uses the same 243-vertex graph and witness sum. Minimality here covers only the specified abelian Cayley class.

The equivalence, restricted order obstruction and 243-vertex example are checked. The change of coordinates and small graph scan are separate Python checks.

## Rooted Pursuit of an Invisible Lethal Robber on Cycles and Trees

[PDF](rooted-lethal-ring.pdf) · [Verification](rooted-lethal-ring-verification.zip) · [Audit](rooted-lethal-ring-audit.txt)

Likely priority for the matching n + 1 upper bound on rooted cycles with central survivor feedback. Saini, Saxena and Mondal give the lower bound. The distributed gap remains open in this comparison.

Lean checks the resource invariant, numerical descent and final-pair count. The strategy, adversary and tree classification are proved in prose.

## Cooling the Hypercube with a Rainbow Sperner Family

[PDF](cube-cooling-note.pdf) · [Verification](cube-cooling-note-verification.zip) · [Audit](cube-cooling-note-audit.txt)

Expository proof. Bonato, Marbach, Marcoux and Mishura already proved the formula and used the same two-coordinate induction. The verification package includes a Lean construction and small exact computations.

Lean checks the antichain construction in every dimension and the separation inequality. The graph process and upper bound are in prose.
