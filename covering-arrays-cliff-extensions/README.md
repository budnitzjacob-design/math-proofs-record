# Covering Array Upper Bounds via Cliff Extension and Kernel-Checked Certificates

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*  
December 25, 2026

[Article](https://jacobbudnitz.com/mathematics/covering-arrays-cliff-extensions) · [Paper](covering-arrays-cliff-extensions.pdf) · [TeX](covering-arrays-cliff-extensions.tex) · [`ca-tools` PR #400](https://github.com/chrispbsmolen/ca-tools/pull/400) · [Claims CSV](claims.csv) · [Checksums](SHA256SUMS)

Twenty-six strictly non-dominated covering arrays improve forty-two live upper bounds on $\operatorname{CAN}(t, k, v)$ in the maintained `ca-tools` table across strengths $t \in \{2, 3, 4\}$ and alphabets $v \in \{3, 4, 5, 6, 7, 8, 9\}$, including reductions of up to 48 rows (`CA(184; 3, 66, 4)`) and zero-row-overhead free-column streaks of up to six columns (`CA(160; 2, 303, 8)` and `CA(260; 3, 133, 4)`).

## All twenty-six arrays checked in `ca_verify`, `ca_crosscheck`, and Lean 4.37.1

All twenty-six arrays pass `ca-tools`'s official `tools/check_submission.py` (`ca_verify` + `ca_crosscheck`, 26/26 `PASS`, `exceeds_table`) and are independently certified inside Lean 4.37.1 Core in [covering-arrays-cliff-extensions.zip](covering-arrays-cliff-extensions.zip) via bit-packed big-integer indicator certificates with zero `sorry`, zero `native_decide`, and only `[propext, Classical.choice, Quot.sound]`:

- Strength $t = 4$: `CA_379_4_40_3_verified`
- Strength $t = 3$: `CA_184_3_66_4_verified` .. `CA_231_3_70_4_verified`, `CA_246_3_87_4_verified`, `CA_260_3_133_4_verified` .. `CA_289_3_139_4_verified`, `CA_538_3_158_5_verified`, `CA_879_3_129_6_verified`, `CA_1138_3_97_7_verified`
- Strength $t = 2$: `CA_144_2_157_8_verified` .. `CA_146_2_159_8_verified`, `CA_160_2_303_8_verified`, `CA_136_2_31_9_verified`, `CA_142_2_32_9_verified`, `CA_189_2_284_9_verified` .. `CA_191_2_286_9_verified`

## Reproduction

```sh
shasum -a 256 -c SHA256SUMS
unzip covering-arrays-cliff-extensions.zip -d ca-proof
cd ca-proof/lean
bash verify_all.sh 4
```

Jacob Budnitz selected covering array upper bounds, directed the cliff-extension campaign and Lean 4 verification standard, and reviewed the submission and manuscript. Google Gemini (Antigravity) audited `ca-tools`, implemented `extend_ca.cpp` and the Lean 4.37.1 big-table verifiers, ran the searches on local hardware, assembled PR #400, and drafted the manuscript.
