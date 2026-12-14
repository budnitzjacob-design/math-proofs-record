# Closed prince tours on even squares

Run sh replay.sh with elan and Python 3 in this directory. Lean 4.36.0 uses no external libraries. The script checks declaration types, transitive axioms, all 120 example cycles and the comparison log. Run tectonic edition/prince-tour.tex for the article.

## Proof map

All names are in PrinceTour. The sole theorem is mella_open_problem_iff. For n at least one it proves that a closed tour exists exactly for odd k from 1 to 2n − 1. IsClosedTour requires a nonempty list without duplicates, all cells on the board, coverage of every cell, all consecutive distances and the wraparound distance. Subtracting one from both coordinates identifies this with Mella's three conditions on p. 36 of BICA 101 (2024). This indexing comparison is prose.

* prince_tour_necessity gives the obstructions. splice_two_cycles preserves every uncut edge and tour_k_eq_1 handles unit jumps.
* blockPair_spec and chainSeq_spec verify the diagonal paths and how they concatenate. extremal_tour_spec proves the whole cycle on side k+1 and the distinguished edge.
* ringCycle_spec gives the cycles by residue with their directed edges. peel_first_step, corner_splice_coords and peel_inductive_step verify the initial enlargement, arithmetic and induction invariant. prince_tour_sufficiency combines these cases.

The Python programs are illustrative. They are not proof dependencies. check_cases.py uses the equivalent maximum of the absolute changes of x+y and x−y. It checks coverage, cycle closure and retained edges and compares four published tables up to all eight square symmetries, cyclic shifts and reversal. The table on page five is indexed by build_tour(5,9), with the first row at y=9. Earlier tables are from Mella pp.36–37 and Chartrand and Zhang Fig.10. No firstness is claimed for these parameters. The published results and Google DeepMind formalization are credited in the paper.

Source revision https://github.com/budnitzjacob-design/portfolio/commit/4d0d31e89c73c001e16db2a5a31d15cdcc11433c

Run shasum -a 256 -c SHA256SUMS and extract the ZIP before replay.
