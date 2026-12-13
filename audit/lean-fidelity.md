# Lean statement review

The Lean kernel checks that the proofs in `lean/` are correct. It does not check that the formal statements say what the paper says. This record covers that question.

**Verdict: PASS WITH NOTES.** `RegProd.theorem1` states Theorem 1 exactly (EQUAL): for all prime powers $p,r\equiv3\pmod 8$, possibly equal, an integer matrix of order $4(pr)^2$ with entries $\pm1$, $HH^{\mathsf T}=4(pr)^2I$ and every row and column sum $2pr$. The six order statements carry the correct numerals.

## Process

1. The definitions and statements were written before any proof, with `sorry` bodies, in two stages on a `lean` branch of this repository: the product mechanism (Lemma 3, Proposition 4, the Section 7 reduction, an instance at $q=3$) and then the construction (Lemmas 5 and 6, Theorem 1, six orders). The orchestrating agent (Claude Opus) read every statement against the paper before proofs began.
2. At each stage a cold review by a process-separated Claude Opus agent compared every definition and statement with `paper/main.tex`, entry by entry for the data tables, and checked non-vacuity numerically (the instance at $q=3$; a literal Python transcription of the construction at $q=3$, 11 and 19 with three generators each, prime fields only). Both reviews returned PASS WITH NOTES with no required change. [Product mechanism](lean/fidelity-review-tier-a.md) · [Construction](lean/fidelity-review-tier-b.md)
3. The statements were then frozen and the proofs written by a Claude Sonnet prover. At each round the orchestrator checked that the statement text was unchanged, that no `sorry`, `admit`, `native_decide` or new axiom appeared, and read the axiom report from the CI log. [Round reports](lean/)

## Statements

| Lean | Paper | Mark |
|---|---|---|
| `IsSign`, `IsComplementary`, `IsSignedCoord`, `IsConcentrated`, `IsRegularHadamard` | Sections 1–2 | EQUAL |
| `RightCondition` | condition (right), matrix form | EQUAL; its equivalence with the Fourier form is argued in the paper and was checked by hand in the review, not formalized |
| `prodF` | Proposition 4, displayed formula | EQUAL |
| `gs_regular` | Lemma 3 | STRONGER, benign (fixes the common sum $2k$) |
| `prodF_sign_and_sum` | Proposition 4, sign and sum | STRONGER, true (fewer hypotheses) |
| `prodF_complementary_of_right`, `right_of_prodF_complementary` | Proposition 4, both directions (odd $t>1$ for the converse) | EQUAL |
| `regular_of_product` | Section 7, first sentence | EQUAL to the reduction; not Theorem 2 |
| `build`, `build2`, data tables, `Wfun`, `Kmat`, `fhat` | equation (build), Section 5 table, Lemma 5 | EQUAL; `fhat` pairs with $\psi(\det(y,d))$, reversed relative to the paper, so `lemma5_fourier` carries $-\eta(c)$ |
| `lemma5_K`, `lemma5_fourier_zero`, `lemma5_fourier` | Lemma 5 for $h=4$ and the Section 5 display of $K$ | EQUAL up to the reversed pairing, which flips the sign of the Gauss-sum term; $\overline G=-G$ and $\lvert G\rvert^2=q$ are not restated (the formalization proves $G^2=-q$) |
| (none) | Theorem 2 | NOT STATED; its case $r\equiv3\pmod 8$ follows from `regular_of_product` and `right_input` |
| `right_input`, `concentrated_input` | Lemma 6 | EQUAL (hypothesis `IsGen z` is stronger than the paper's condition on $g$, which only weakens the lemmas; generators exist) |
| `theorem1`, `order_209` … `order_913` | Theorem 1; Section 11 | EQUAL |

The formal proof of Proposition 4 differs from the paper's (an integer correlation identity and a parity count instead of the Fourier transform), and so does the derivation of $K$ in Lemma 5 (no matrix $R$); paper Section 12 describes both.
