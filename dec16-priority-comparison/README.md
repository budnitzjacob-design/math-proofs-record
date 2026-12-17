# Priority review of fourteen papers

December 16, 2026

[Public priority index](https://jacobbudnitz.com/math-proof-priority.html) · [Reviewed website revision](https://github.com/budnitzjacob-design/portfolio/commit/325d66657699f701faf7610968a6882b4c3d6782)

This review supersedes the provisional assessments for these papers. The ten chemistry submissions and four chess and language submissions map to fourteen papers. The two-tree questions have separate papers. The two energy submissions share one. Priority refers to the specified mathematical claim. We make no separate claim about first formalization.

## Likely priority

**[Small divisors on Ferrers rook graphs](https://jacobbudnitz.com/mathematics/ferrers-rook-divisors/).** The board itself is prior. [Jensen, Morvai, Speeter, Welch and Yeomans](https://doi.org/10.46787/pump.v8i.4174) draw it as F5 in Figure 7. Page 82 argues against degree four in the proof of Theorem 4.6. Case four of Conjecture 3.3 predicts five. Three chips in the corner and one at (2,2) suffice. The likely first contribution is the correction and its unbounded extension. On rows of lengths m, 2, followed by m−2 ones, the proposed minimum is 2m−3 while m chips suffice. The guaranteed gap is at least m−3. There is no assertion of exact gonality for all m.

An independent finite check used the reduced graph Laplacian B. Two effective divisors of the same degree are equivalent exactly when their difference with the corner coordinate omitted lies in the integer column lattice of B. Multiplying by the adjugate and taking residues modulo the determinant tests this without numerical inversion. Of 108 classes represented in degree three none could reach all eight targets. Of 252 represented in degree four exactly one could, including the displayed placement. A lower degree winner could be enlarged to degree three, so the exact value is four. The earlier published contrary assertion, direct comparison of the same board, later citation checks and the general certificate support the priority assessment. They do not prove absence of an unpublished correction.

**[Minimum Sombor index of a two-tree](https://jacobbudnitz.com/mathematics/two-tree-sombor-minimum/).** Retain likely priority for proving uniqueness and correcting the numerical minimum. [Du, You, Liu and Huang](https://doi.org/10.3934/math.2023967) already conjectured the path-square structure and illustrated both parities. No claim to the graph itself.

## Likely novel, no firstness award

**[Two-tree coindex](https://jacobbudnitz.com/mathematics/two-tree-coindex/).** The same [Conjecture 3.1](https://doi.org/10.3934/math.2023967) proposes the opposite extremum for the nonedge sum. The family grown from a five-vertex fan exceeds the proposed numerical bound for every order from nineteen. Nineteen is a sufficient threshold for the exhibited argument. Neither the first possible counterexample order nor the true maximum follows.

**[Two Sombor indices at fixed cycle rank](https://jacobbudnitz.com/mathematics/sombor-cut/).** [Albalahi, Theorems 2.2 and 2.3](https://doi.org/10.47443/dml.2026.217), published October 27, covers ℓ ≥ 3 and n ≥ 2ℓ + 1. Only n = 2ℓ − 1 and 2ℓ receive a novelty assessment. At 2ℓ the complementary maximum requires one leaf and all remaining degrees three. The minimum hyperbolic index still requires degrees two and three. The earlier bicyclic exception concerns ℓ = 2, and work on the complementary minimum concerns the opposite optimization. A six-vertex witness alone would not establish the general result.

## Prior results and direct consequences

**[Szeged–Wiener equality](https://jacobbudnitz.com/mathematics/szeged-wiener-equality/).** Withdraw the previous novelty assessment. [Zixuan He, Theorem 1](https://doi.org/10.5281/zenodo.25144517), December 13, gives the entire classification for [Zhang and Li’s Problem 7](https://arxiv.org/abs/2609.20025). On the cycle 0,u,c,v,0 the two adjacent enlarged edges have a−2 and b−2 private vertices. This is exactly the submitted H(a,b). The cone parameters are i = r, j = s and path length k−1 = 10−r−s. Requiring k ≥ 3 gives nine of He’s ten cones. The additional pair (2,7) has a single connecting edge and gap 1 + 6 + 13 = 20. All ten graphs were rebuilt and checked for distinctness, biconnectivity and gap. [Tony Newton, Proposition 1](https://doi.org/10.5281/zenodo.24440844), November 22, gives the join identity even for disconnected bases. His edge term x + y + xy equals (1+x)(1+y)−1.

**[Euler–Sombor domination](https://jacobbudnitz.com/mathematics/euler-sombor-domination/).** Withdraw the previous novelty assessment. [Tony Newton, Lemma 2.1 and Theorem 3.1](https://doi.org/10.5281/zenodo.24402919), November 20, provides the tree reduction and all connected maxima. For domination number two the complement is a perfect matching at even order and a three-vertex path plus a matching at odd order. For larger domination number his external degrees n−2γ+1,1,…,1 agree with the submitted split optimum because the clique has size n−γ. His optimization is unrestricted.

**[Rectangular bishop graphs](https://jacobbudnitz.com/mathematics/bishop-odd-coloring/).** Both formulas precede this publication. [Pullagurla](https://doi.org/10.5281/zenodo.24864369) credits [Gonzalez, Theorem 18](https://doi.org/10.5281/zenodo.21994869). Taking exponent two in Pullagurla’s power theorem gives both formulas since an independent set meets each open bishop neighborhood at most twice. [He](https://doi.org/10.5281/zenodo.25029837) explicitly lists the rectangular values. No exclusive judgment between the earlier authors is needed.

**[Wiener minus eccentricity](https://jacobbudnitz.com/mathematics/wiener-eccentricity-trees/).** [Cambie, Theorem 5.1](https://arxiv.org/abs/2005.03864), 2021, proves the stronger connected-graph result and already uses deletion of an off-diameter leaf. [Darabi et al.](https://arxiv.org/abs/2103.02307) give the order-eight tie. Counting ancestors reduces the finite tree base to eight in this exposition.

**[Wheeler letter maps](https://jacobbudnitz.com/mathematics/wheeler-letter-maps/).** [D’Agostino and Paradiso, Theorem 2 and Remark 4, page 15](https://arxiv.org/pdf/2606.29405v3) contain the criterion and the binary witness. Relabel 0 and 1 as a and b and drop the first term. The resulting sequence is exactly the one in the submission. Decreasing images use the original comparison. Equal images produce lengths j, j+2, j+1 and the same peak. This is a direct extension, without a claim that the authors stated the full letter-map equivalence. [DeepMind’s formalization](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2606.29405) also covers the source criterion.

**[Finite observations](https://jacobbudnitz.com/mathematics/finite-observation/).** [Hayashi and Kamigaito, equation 2 and the discussion of Theorem 4.1](https://arxiv.org/abs/2509.22598) give the capacity argument. Binary encoding of realized patterns and membership coordinates give the converse with unrestricted predicates. This is not an efficient learning theorem.

**[Line graph signature](https://jacobbudnitz.com/mathematics/line-signature-density/).** [Paone and Paone, Lemma 2.2 and Proposition 5.2](https://aletheia-technologies.it/research/line-graph-signature-beyond-the-2-core/reader/) give the shifted spectrum and cycle-rank bound. Counting eigenvalues yields the two density conditions. No general solution.

**[Nonsingular graph energy](https://jacobbudnitz.com/mathematics/nonsingular-energy-bounds/).** McClelland’s determinant bound gives the sparse estimate. [Akbari, Dabirian and Ghasemi](https://arxiv.org/abs/2207.04599) have stronger overlapping estimates. The ten real numbers are a limitation of a relaxation, not a graph spectrum.

## Mixed evidence, no priority award

**[Elliptic and diminished Sombor energies](https://jacobbudnitz.com/mathematics/sombor-energy-weights/).** [Trureturing](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/EllipticSomborEnergyIntegerRefutation.html) already gave the two squares and elliptic energy 144. The [edgeless case](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/DiminishedSomborEnergyRefutation.html) gives zero diminished energy. The [October 27 statement by Newton](https://doi.org/10.5281/zenodo.23690166) excludes a positive rational multiple of √2 for ordinary energy when a nonzero rational eigenvalue exists. At regular degree r the eigenvalue r and the weights 2r²√2 and 1/√2 give both regular exclusions. This comparison uses the dated public theorem statement. The [subsequent sign criterion](https://doi.org/10.5281/zenodo.24750638) is close in method. No exact earlier all-biregular theorem was verified. Neither regular examples nor a missing search hit settle firstness for the full family or the split-graph calculation.

**[Zagreb density](https://jacobbudnitz.com/mathematics/zagreb-density/).** [Došlić, Stevanović and Vukičević, Section 6](https://doi.org/10.47443/dml.2025.169) already use clique coronas and the limiting ratio giving square-root growth. The strict sufficient bound does not close their interval. The density estimate also follows from summing the induced edge counts on sets of vertices of degree at least t. Each edge is counted min(dᵤ,dᵥ) times, and dᵤdᵥ ≤ Δ min(dᵤ,dᵥ). This gives the bound directly by maximum average degree. No firstness or sharp constant claimed.

## Evidence limits

The comparison used public primary texts and dated deposits, title and citation searches in OpenAlex, DataCite records, arXiv, GitHub, QED.bot, Project Diderot, AutoXiv and AI Science Tracker. Coverage is finite. Likely priority is a historical judgment based on the public record examined on December 16, 2026. A novelty assessment does not establish chronological priority. No claim of firstness is made for the verification software.

Reproduce the finite comparisons with Python 3, NetworkX and SymPy by running `python3 objects.py`. The program checks the specific graphs and finite chip distributions. The general arguments are in the papers.
