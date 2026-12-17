# Social choice, networks and games

Jacob Budnitz · December 16, 2026  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

This collection of fifteen preprints records the attached proofs and their limits. Eight topics have earlier editions in this repository. The dates of those editions stand. The public release history documents disclosure of these files. Historical priority for any additional result remains unresolved.

## Papers and comparisons

Each row links to the revised paper, its exact audited Lean types and the public preprint used for comparison. Prior work on an example, a numerical bound and a general theorem can have different priority.

| Paper | Lean | Source | Comparison |
|---|---|---|---|
| [1. Ordinal opinion dynamics](t01/paper.pdf) | [14 types](t01/types.txt) | [2611.24449v1](https://arxiv.org/abs/2611.24449v1) | The source already gives a synchronous cycle. The contribution under study is an entire family with an asynchronous potential. [Earlier edition](../ordinal-masks/README.md) |
| [2. Coalitional entropy](t02/paper.pdf) | [12 types](t02/types.txt) | [2611.41712v1](https://arxiv.org/abs/2611.41712v1) | Katar supplies the spectral question and interlacing context. Compare the entropy sandwich and collision identity separately with general matrix inequalities. |
| [3. Randomized EJR+ feedback](t03/paper.pdf) | [13 types](t03/types.txt) | [2608.30111v1](https://arxiv.org/abs/2608.30111v1) | Connor already supplies the deterministic sequences and constants. The proposed advance transfers the bound to randomized learners with a fixed hidden profile. |
| [4. Stable seating](t04/paper.pdf) | [11 types](t04/types.txt) | [2607.27102v1](https://arxiv.org/abs/2607.27102v1) | Glitzner gives the algorithm. The new claim under review is a lower bound for every stable bundle under strict preferences. |
| [5. Cluster patterns](t05/paper.pdf) | [15 types](t05/types.txt) | [2512.18016v2](https://arxiv.org/abs/2512.18016v2) | The submitted examples use 1,064 and 6,441 agents. The linked edition has smaller witnesses for both patterns. No size record is claimed. [Earlier edition](../cluster-patterns/README.md) |
| [6. Top-k distortion](t06/paper.pdf) | [9 types](t06/types.txt) | [2607.03564v2](https://arxiv.org/abs/2607.03564v2) | The paper proves a sufficient quadratic threshold. The linked edition gives a stronger linear threshold. The least cutoff remains a separate question. [Earlier edition](../top-k-threshold/README.md) |
| [7. Tournament colorings](t07/paper.pdf) | [11 types](t07/types.txt) | [2601.23246v1](https://arxiv.org/abs/2601.23246v1) | Theorem 13 of the preprint gives the upper bound. The advance under study is the exponential lower bound in the number of zero steps, matching the growth rate for all-zero sequences. |
| [8. Heterogeneous matroids](t08/paper.pdf) | [11 types](t08/types.txt) | [2606.11494v1](https://arxiv.org/abs/2606.11494v1) | The linked edition already discusses the four-item obstruction and gives a sharper formula. The example leaves the universal common-matroid conjecture undecided. [Earlier edition](../matroid-envy/README.md) |
| [9. State costs](t09/paper.pdf) | [11 types](t09/types.txt) | [2611.36033v1](https://arxiv.org/abs/2611.36033v1) | The alternator is prior work. The upper bound for arbitrary finite machines concerns the semi-perfect threshold only. [Earlier edition](../state-cost/README.md) |
| [10. Matching with contracts](t10/paper.pdf) | [16 types](t10/types.txt) | [2612.05955v1](https://arxiv.org/abs/2612.05955v1) | The source treats matchings. The extension uses bundles of contracts and the stated substitutability assumptions. [Earlier edition](../dec16-six-manuscripts/README.md) |
| [11. Coalitional majority](t11/paper.pdf) | [8 types](t11/types.txt) | [2611.19021v1](https://arxiv.org/abs/2611.19021v1) | Separate impossibility from the minimum cycle sizes of four for weak orders and five for strict orders. Earlier CP-majority examples require further comparison. [Earlier edition](../dec16-six-manuscripts/README.md) |
| [12. Half-electorate voting](t12/paper.pdf) | [8 types](t12/types.txt) | [2611.26224v1](https://arxiv.org/abs/2611.26224v1) | Immunity already appears in an earlier default construction. The parity rule also gives full option sets. Its Lean module matches the linked edition. [Earlier edition](../half-electorate-options/README.md) |
| [13. Penalized Nash welfare](t13/paper.pdf) | [17 types](t13/types.txt) | [2612.02868v1](https://arxiv.org/abs/2612.02868v1) | The proposed MMS threshold is a strengthening of the cited algorithm's guarantees. One execution suffices to disprove a universal guarantee. The limiting bound uses a separate argument. |
| [14. Reflexive subtraction](t14/paper.pdf) | [15 types](t14/types.txt) | [2612.03458v1](https://arxiv.org/abs/2612.03458v1) | Maki proves minimality. The question here concerns a least element. The family in all dimensions goes beyond testing one finite pair. |
| [15. Partition matroid compatibility](t15/paper.pdf) | [18 types](t15/types.txt) | [2611.37774v1](https://arxiv.org/abs/2611.37774v1) | The source defines compatibility. The examples give a lower bound of twelve for any universal locality cutoff. They give no upper bound. |

## What was checked

Run `sh verify.sh` here with elan, Lean 4.36.0 and Python 3. The script builds each module in isolation and compares its declaration types and axiom reports against the included records. The 189 queries report only subsets of propext, Classical.choice and Quot.sound. These checks concern the encoded statements. Read the scope section in each paper for steps supplied by the written argument. Compile an individual paper with `tectonic paper.tex` in its folder.

The independent [enumeration](check.py) examines every restriction of each of the five partition pairs in paper 15. Only the full ground set is incompatible in each case. The same script checks the arithmetic of paper 13 and tests the revised subdivision counts for the first thousand parameters. The proof uses mr small goods so that each of m recipients can take r and each of r comparison bundles can take m.

The last three questions are strengthenings motivated by the cited works. No attribution of those exact conjectures to the source authors is intended. The comparison covers the linked versions. It does not exclude earlier examples in other papers or datasets.

## Contributions and use of AI

Jacob Budnitz directed the research and set verification standards. Gemini assisted in developing the arguments, drafting and formalization. OpenAI Codex checked the cited preprints, revised the papers, repaired the subdivision argument, replayed the Lean files and wrote the independent enumeration and release checks.
