# Verification packages, December 16, 2026

Jacob Budnitz  
*Compute sponsored by [Luminal](https://www.luminal.com/)*

[Website source revision](https://github.com/budnitzjacob-design/portfolio/commit/325d66657699f701faf7610968a6882b4c3d6782). Verify with `shasum -a 256 -c SHA256SUMS` here. Extract each verification ZIP separately and run `sh verify.sh` with elan, Lean 4.36.0 and Python 3.11 or newer. Each package includes the TeX source and the exact type and axiom audit. See the individual scope statements below.

## Counterexamples to the Sombor coindex bound for two-trees

[PDF](two-tree-coindex.pdf) · [Verification](two-tree-coindex-verification.zip) · [Audit](two-tree-coindex-audit.txt)

Du and coauthors proposed the path square. The likely new part is the family exceeding their coindex bound for every order from 19 onward. No firstness or optimal threshold claimed. [Comparison source](https://doi.org/10.3934/math.2023967).

The written proof gives the infinite family. The supplied Python certificate reconstructs the graphs and verifies exact radical signs using rational bounds.

## A defect formula for strong dichotomy counts

[PDF](even-dichotomy-defect.pdf) · [Verification](even-dichotomy-defect-verification.zip) · [Audit](even-dichotomy-defect-audit.txt)

The earlier theorem gives a signed counting identity for odd half-size. This paper gives the general defect formula, identifies an even-case obstruction and exhibits two even failures. Priority is provisional.

Lean checks the defect and parity theorems and the subgroup obstruction. The supplied Python enumeration verifies the displayed full inventory values.

## Reflection and evenness in enharmonic systems

[PDF](enharmonic-reflection-families.pdf) · [Verification](enharmonic-reflection-families-verification.zip) · [Audit](enharmonic-reflection-families-audit.txt)

Alons already gives the standard seven-entry example. This paper gives explicit infinite families, a prime-weight rigidity result and a seven-entry enumeration. Priority is provisional.

Lean checks the families, prime-weight rigidity and the enumeration under the manuscript definitions.
