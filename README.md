# Counting rectangular tableaux with exceptional runs

A run is a maximal stretch of consecutive labels in the same row. Choose a divisor $d$ and allow exactly $b$ runs with lengths that break the divisibility rule. They can occur anywhere. For example, a three-row rectangle of width six has **324** standard Young tableaux with exactly two odd runs.

**The finite formula is proved in Lean.** For any height, width and budget, cut at the exceptional runs. A residue-dependent coordinate shift converts the $b+1$ remaining gaps to ordinary lattice walks. A signed sum of multinomials counts each gap. Recording its boundary colors prevents overcounting when two runs would merge.

[Illustrated proof](BoundedRuns.pdf) · [Text proof](Proof.md) · [Lean source](BoundedRuns.lean) · [Verification log](Lean-check.txt) · [Exact comparisons](counts.txt)

## Where the result fits

[Niu, Question 16](https://arxiv.org/pdf/2610.03038#page=11) asks which run restrictions preserve polynomial recurrences. For fixed height, divisor and budget, the finite formula is a binomial sum. The written argument applies [Bostan, Lairez and Salvy, Theorem 3.5 and Corollary 3.6](https://arxiv.org/pdf/1510.07487#page=17). The generating function is a diagonal of a rational power series over the rationals. Consequently the counts obey a linear recurrence with polynomial coefficients. Finite addition gives the same conclusion for at most $b$ exceptions.

This is a sufficient condition. The general classification and growing budgets remain open here. [Zhu's two negative results](https://arxiv.org/abs/2612.33707) concern different restrictions. No claim of priority or independent human review.

## Formal statement

```lean
theorem bounded_exception_formula (k d b n : Nat) (hd : 0<d) :
    tableaux k d b n = formula k d b n
```

All names below are in `RunShift`. The left side sums indicators over all length-$kn$ row words. It requires weakly decreasing row counts at every prefix, rectangular final content and exactly $b$ nonmultiple maximal runs. The right side sums over a bounded list of cut records, multiplying the alternating multinomial scores. No recurrence, enumeration hypothesis or reflection principle is assumed.

| Theorems | What they verify |
| --- | --- |
| `chunk_fiber`, `allowed_iff` | Unique decomposition and the tests for touching exceptions |
| `chamber`, `gap_iff` | The coordinate shift and path correspondence for any number of rows |
| `reflection`, `alternating_multinomial` | Wall cancellation and the signed factorial formula |
| `score_count`, `unique_description` | Boundary blocks and inverse maps back to the row word |
| `product_formula`, `box_covers` | Independent gaps and explicit finite bounds |
| `partition`, `bounded_exception_formula` | Exact equality for all sizes, including width zero |

The row-word interpretation of array fillings and the binomial-sum argument for P-recursiveness are explained in [Proof.md](Proof.md). These two steps are outside Lean. The formal result is the finite counting identity. No explicit minimal recurrence is asserted.

## Reproduction

Stock Lean 4.24.0, revision `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. Only the implicit Init library is used. No mathlib or third-party Python dependencies. With that Lean version and Python 3.10 or later, run from a fresh checkout in Bash.

```sh
set -eo pipefail
lean --version
lean -j1 -M 1500 -o BoundedRuns.olean BoundedRuns.lean 2>&1 | tee replay.log
python3 -B audit.py replay.log
python3 -B check.py > recount.txt
diff -u counts.txt recount.txt
shasum -a 256 -c SHA256SUMS
```

The source contains 2,279 lines through the last namespace closure. Inspection commands follow. The audit checks every one of the 169 theorem reports, including private lemmas. The only dependencies reported are drawn from `propext`, `Classical.choice` and `Quot.sound`.

The separate exact tests compare 744 rectangle coefficients, 84 complete distributions by literal word enumeration, and 37,328 individual gaps. The rectangle checker permutes starts and adds a suffix offset. The single-gap checker follows the Lean convention of permuting targets and subtracting a prefix offset. Equal residues make the offset difference constant at both ends, and inverting the permutation preserves the sign. The checks cover small instances only. The Lean formula is a mathematical finite sum and the test program uses a faster regrouping.

## Credit

@Fierthraix · MIT. OpenAI Codex developed the mathematical argument, formalization, note and tests.
