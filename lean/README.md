# Lean formalization

This directory proves Theorem 1 of the paper in Lean 4 with Mathlib, together with Lemma 3, Proposition 4 in both directions, the reduction at the start of Section 7, Lemma 5 for $h=4$ (with the opposite sign on the Gauss-sum term, from the reversed pairing), Lemma 6, and six explicit orders. Theorem 2 is not stated in Lean; its case of a prime power $r\equiv 3\pmod 8$ follows from the reduction and Lemma 6. Its other cases, Section 6, Theorems 9 and 10, Proposition 11 and the computations of Section 11 are not formalized.

- `RegProd/Defs.lean` defines sign quadruples, complementarity, concentrated systems, condition (right) in its matrix form (`RightCondition`), regular Hadamard matrices and the product map of Proposition 4.
- `RegProd/Statements.lean` and `RegProd/Theorems.lean` state and prove Lemma 3 (`gs_regular`), Proposition 4 (`prodF_sign_and_sum`, `prodF_complementary_of_right`, `right_of_prodF_complementary`) and the Section 7 reduction (`regular_of_product`). `RegProd/Instance3.lean` checks an explicit pair at $q=3$ (`instance3_regular`, order 324).
- `RegProd/Build.lean` defines the construction (equation (build)), the data tables of Section 5, $W$, $K$ and the plane transform; `RegProd/TierB.lean` states and proves Lemma 5 (`lemma5_K`, `lemma5_fourier_zero`, `lemma5_fourier`), Lemma 6 (`right_input`, `concentrated_input`), Theorem 1 (`theorem1`) and `order_209`, `order_473`, `order_649`, `order_737`, `order_817`, `order_913`.
- `RegProd/Plane/` is copied, with the proofs unchanged, from the formalization of J. Kline, *Hadamard matrices of order* $2^s q^2$, version 0.2.0, [doi:10.5281/zenodo.25078834](https://doi.org/10.5281/zenodo.25078834) (GPL-3.0-only): $\mathbb F_{q^2}$ as pairs over $\mathbb F_q$, generators and lines, the matrix $C$, the Gauss sum and character sums. The only changes are the namespace, imports and making four helper lemmas public. Each file names its source.
- The other files hold the proofs.

`RegProd.theorem1` states: for all prime powers $p,r\equiv3\pmod 8$ there is an integer matrix of order $4(pr)^2$, indexed by `Fin (4 * (p * r) ^ 2)`, with entries $\pm1$, $HH^{\mathsf T}=4(pr)^2I$ and every row and column sum equal to $2pr$. It takes no hypotheses beyond these.

## Build

With [elan](https://github.com/leanprover/elan) installed, run `make lean` in the repository root, or in this directory

```sh
lake exe cache get
lake build RegProd
lake env lean RegProdAudit.lean
```

The toolchain is pinned in `lean-toolchain` (Lean v4.36.0) and Mathlib in `lake-manifest.json` (tag v4.36.0). The last command prints the axioms of each principal declaration; every one depends only on `propext`, `Classical.choice` and `Quot.sound`. The expected output is in [`../evidence/lean.txt`](../evidence/lean.txt). The workflow `.github/workflows/lean.yml` runs the same build and fails on any placeholder or other axiom.

[Statement review](../audit/lean-fidelity.md)
