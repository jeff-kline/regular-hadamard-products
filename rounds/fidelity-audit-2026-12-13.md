# Lean statement-fidelity audit, 13 December 2026

Auditor: Claude Opus, fresh context, read-only (process-separated AI review). Scope: lean/RegProd/Defs.lean, Statements.lean, Theorems.lean, Instance3.lean at branch `lean` commit 93ab0bc (R-01, proofs `sorry`). Verdict: PASS WITH NOTES.

| Lean item | Paper | Mark |
|---|---|---|
| IsSign, IsComplementary, IsSignedCoord, IsConcentrated, IsRegularHadamard | §1–2, Introduction | EQUAL |
| RightCondition (shift form) | (right) and "P0P2ᵀ − P1P3ᵀ symmetric" | EQUAL; the equivalence with the Fourier form is argued in the paper, checked by hand by the auditor, not formalized |
| gconj, prodF | Proposition 4 display | EQUAL, coordinate by coordinate |
| gs_regular | Lemma 3 | STRONGER, benign (fixes the sum 2k; existence form) |
| prodF_sign_and_sum | Proposition 4, sign and sum | STRONGER, true (fewer hypotheses) |
| prodF_complementary_of_right | Proposition 4, sufficiency | EQUAL (hcard, hs kept to match the paper) |
| right_of_prodF_complementary | Proposition 4, necessity for odd t > 1 | EQUAL |
| regular_of_product | §7, first sentence (reduction) | WEAKER than Theorem 2; must be described as the general product theorem, not as Theorem 2 |
| Instance3 | non-vacuity | true by the auditor's numerical check (U3, A3, the product, the 324×324 array); needed: card lemma and an end-to-end application of regular_of_product |

Required: (1) card lemma and capstone application in Instance3 (already in the R-02 brief as `instance3_regular`); (2) describe regular_of_product as the reduction of §7 (Proposition 4 with Lemma 3), and say Theorems 1 and 2 also need the right-input constructions. Optional: a lemma proving RightCondition ⇔ the Fourier form; docstrings noting unused hypotheses.
