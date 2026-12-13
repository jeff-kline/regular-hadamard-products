# Reproducing the paper

From the repository root run `make verify PYTHON=/path/to/python3`. It needs make, Python 3.9 or later with NumPy, and a C++17 compiler; no downloads or searches are needed. It runs on one core in about 20 seconds and uses about 64 MB for the largest character table. Each target compares its complete output with a pinned transcript in [`evidence/`](evidence) and prints a MATCH line. Run Python with assertions enabled (no `-O`); the scripts refuse to run otherwise.

- `make periods` compiles [`code/periods.cpp`](code/periods.cpp) and recomputes the five rows of the table in Section 6. For each prime it checks primality and $p\equiv 7\pmod{16}$, iterates the generator to its first return to the base field, accumulates the eight period sums, and checks the norm equation and both quadratic equations of Lemma 7. [Transcript](evidence/periods.txt)
- `make products` runs [`code/verify_products.py`](code/verify_products.py). It checks the polynomial identities of Lemmas 6 and 7 on the coordinate vectors and their pairwise sums, the right inputs at 7 and 23, the nine examples of Section 11 by exact modular transforms modulo a prime greater than twice the order, both orientations of 11 and 23, a nonprime field at $27\cdot 11$, and the full matrix and Gram matrix at order 324. [Transcript](evidence/products.txt)
- `make design` runs [`code/verify_design.py`](code/verify_design.py). It checks the coefficient identities of Theorem 9, weak amicability and the $T$-matrix identity at orders 9, 121, 361 and 729, and the eight-variable design of order 72 coefficient by coefficient. [Transcript](evidence/design.txt)
- `make tables` runs [`code/check_tables.py`](code/check_tables.py). It compares the 48 printed sign strings with the verification script, the five period rows with the C++ transcript, and the nine example rows with the correlation transcript. [Transcript](evidence/tables.txt)

The checks share their data with the paper; they confirm the printed tables and the stated identities, and no proof in the paper depends on them.

**Lean.** The directory `lean/` builds with `lake build RegProd` (Lean v4.36.0, Mathlib v4.36.0, revision `fc4f59e`); `make lean` runs the build and `lake env lean RegProdAudit.lean`, which prints the axioms of each principal declaration. The workflow `.github/workflows/lean.yml` runs the same steps on GitHub and fails on any `sorry`, `admit`, `native_decide` or `axiom` declaration, or on any axiom other than `propext`, `Classical.choice` and `Quot.sound`. The expected report is in `evidence/lean.txt` (42 declarations). Run 49124531238 of the `lean` branch (commit `c8cf817`), whose Lean files differ from `lean/` only in one header comment of `RegProd/TierB.lean` and the package version, printed the same report and found no placeholders. On commit `9b72d2a` of the default branch, the last commit that changes `lean/`, [run 49162154322](https://github.com/jeff-kline/regular-hadamard-products/actions/runs/49162154322) built it in about 2 minutes, printed this report and found no placeholders; run 49126087219 did the same for version 1.0.0 (commit `0dd6276`). [Lean README](lean/README.md) · [Statement review](audit/lean-fidelity.md)

Run `make paper` to rebuild [the PDF](paper/main.pdf) with pdfLaTeX (packages geometry, amsmath, amsthm, amssymb, booktabs, xcolor, fancyhdr, hyperref), using three passes and a fixed timestamp.

The release manifest gives SHA-256 digests of the tracked files. Run `shasum -a 256 -c MANIFEST.sha256` in an extracted candidate to verify them. [Manifest](MANIFEST.sha256)

## Candidate replay

The December 13 candidate checks used GNU Make 3.81, Apple clang 21.0.0, Python 3.9.6 with NumPy 2.0.2, and pdfTeX 1.40.22 (TeX Live 2021). The four targets took about 6, 12, 2 and 0.1 seconds on one core and matched their transcripts, which were produced before the candidate commit. Two builds of the PDF were byte-identical. A replay from a clean extraction of the candidate commit remains to be run. [Audit ledger](audit/LEDGER.md)

The reading copy `paper/main.pdf` has SHA-256 `acc1611b0a0718b1ba0fef3f7f3534979432a3eb498f5a7a8d6ef731702f07bd`; it adds the version DOI to the title page. The PDF in tag `v1.0.1` has SHA-256 `9b20829c6d1d0e87e1e5fb8ccd1d3eb8a506f950c4fc9b30c34c582e6bcf944b`.
