# An Explicit 8₂₁ Knot and Arborescent Links in the Sierpiński Tetrahedron

Jacob Budnitz, December 18, 2026. Compute sponsored by [Luminal](https://www.luminal.com/).

## Replay

Run the following commands from the unpacked directory. The Lean project pins Lean 4.36.0 and uses its standard library. The Python checks use the standard library and should run without Python's `-O` flag.

```sh
python3 verify_sierpinski_knots.py
python3 check_diagram.py
(cd sierpinski_knots && lake build && lake env lean SierpinskiKnots/Audit.lean)
python3 draw_diagram.py
tectonic sierpinski-tetrahedron-knots.tex
```

Lean verifies the vertex-degree recursion, the degree conditions for the tangle operations, and the edge count, cycle, simplification, projected crossings and Alexander minor of the level-six witness. The written proof establishes how the geometric operations act on marked tangle diagrams. The Python replay compares the projected diagram with the [Knot Atlas's 8₂₁ diagram](https://katlas.org/wiki/8_21), checks the Lean coordinate lists against the independent Python reconstruction and recomputes the Jones and Alexander polynomials. A crossing mutation tests the cyclic-order comparison.

The eight tuples match after adding 12 to every arc label cyclically modulo 16. The smaller-level and crossing-minimality questions are separate from this embedding certificate.

## Publication and priority

[Proof archive entry](https://jacobbudnitz.com/mathematics/sierpinski-tetrahedron-knots) ·
[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/394b2a67da4fb43bbd5959666c3ef391c0de05be) ·
[Priority review](https://jacobbudnitz.com/math-proof-priority.html#sierpinski-tetrahedron-knots).

Very, very likely priority for the finite-skeleton embedding of 8₂₁, the full arborescent embedding theorem and the octahedral construction with one crossing retained. The level-six witness settles the named instance of [Espinosa's Question 2](https://arxiv.org/html/2609.24545v1#S6.SS2). The general classification by knot type and the minimum depth of 8₂₁ remain open. [Broden et al.](https://arxiv.org/html/2409.03639#S4) already prove the pretzel case, and Espinosa's Propositions 2 and 3 give the earlier four- and six-point cut counts.
