# Degree-Diameter Bounds from Non-Abelian Semidirect-Product Cayley Graphs

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*  
December 25, 2026

[Article](https://jacobbudnitz.com/mathematics/degree-diameter-nonabelian-cayley) · [Paper](degree-diameter-nonabelian-cayley.pdf) · [TeX](degree-diameter-nonabelian-cayley.tex) · [Generators CSV](cayley_records.csv) · [Checksums](SHA256SUMS)

Seventeen explicit non-abelian semidirect-product Cayley graphs over $\mathbb{Z}_m \rtimes_r \mathbb{Z}_n$ improve standing lower bounds in the degree-diameter problem across diameters $k = 2$ and $k = 3$. Four constructions exceed the best known unrestricted undirected graphs of any kind: $n(14, 3) \ge 981$ (+65 over 916), $n(18, 3) \ge 1791$ (+171, girth 5), $n(19, 3) \ge 1870$ (+232), and $n(20, 3) \ge 2223$ (+265, girth 5). Eleven graphs sweep every consecutive diameter-3 Cayley degree $d = 10, \dots, 20$, and six improve diameter-2 Cayley bounds ($d \in \{18, 19, 20, 26, 27, 36\}$).

## All seventeen constructions checked in Lean 4.37.1

Lean 4.37.1 Core verifies all seventeen theorems in [degree-diameter-nonabelian-cayley.zip](degree-diameter-nonabelian-cayley.zip) with zero `sorry`, zero `native_decide`, and only `[propext, Classical.choice, Quot.sound]`:

| Graph $(d, k)$ | Order $N$ | Group | Lean declaration |
|---|---:|---|---|
| $(14, 3)$ (all-graphs) | 981 | $\mathbb{Z}_{109} \rtimes_{45} \mathbb{Z}_9$ | `Cayley_d14_k3_N981_verified` |
| $(18, 3)$ (all-graphs, girth 5) | 1,791 | $\mathbb{Z}_{199} \rtimes_{92} \mathbb{Z}_9$ | `Cayley_d18_k3_N1791_verified` |
| $(19, 3)$ (all-graphs) | 1,870 | $\mathbb{Z}_{187} \rtimes_{16} \mathbb{Z}_{10}$ | `Cayley_d19_k3_N1870_verified` |
| $(20, 3)$ (all-graphs, girth 5) | 2,223 | $\mathbb{Z}_{247} \rtimes_{68} \mathbb{Z}_9$ | `Cayley_d20_k3_N2223_verified` |
| $(10, 3)$..$(13, 3)$, $(15, 3)$..$(17, 3)$ | 420..1,456 | semidirect products | `Cayley_d{10,11,12,13,15,16,17}_k3_N*_verified` |
| $(18, 2)$, $(19, 2)$, $(20, 2)$, $(26, 2)$, $(27, 2)$, $(36, 2)$ | 208..728 | semidirect products | `Cayley_d{18,19,20,26,27,36}_k2_N*_verified` |

## Reproduction

```sh
shasum -a 256 -c SHA256SUMS
unzip degree-diameter-nonabelian-cayley.zip -d cayley-proof
cd cayley-proof/lean
bash verify_all.sh
```

Jacob Budnitz selected the problem, directed the search and verification standards, and reviewed the manuscript. Google Gemini (Antigravity) audited the tables, implemented the C++20 solver and Lean 4.37.1 verifiers, ran the searches on local hardware, and drafted the manuscript.
