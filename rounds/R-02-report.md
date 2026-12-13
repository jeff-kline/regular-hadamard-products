# R-02 report: all pinned statements proved

No statement or definition text changed (only `sorry` bodies replaced, imports added).
Helper files: lean/RegProd/Reidx.lean, ProdSign.lean, Corr.lean, GS.lean.

CI (3 of 8 runs):
- 49115207662: failed 3m40s (missing imports Mathlib.Tactic, BigOperators.Fin; wrong `show` in sumT).
- 49115619206: failed (GS rowsum/colsum: fin_cases leaves <0,_> numerals that blk lemmas do not match).
- 49116001960 (commit "R-02: numeral lemmas for row/column sums"): SUCCESS, 3m24s. No `sorry` warnings, no errors.

`#print axioms` for gs_regular, prodF_sign_and_sum, prodF_complementary_of_right, right_of_prodF_complementary, regular_of_product, U3_concentrated, A3_sign, A3_complementary, A3_sums, A3_right, instance3_regular: all [propext, Classical.choice, Quot.sound]. No sorryAx, no native_decide (Instance3 uses `decide +kernel`).

Proof routes: Prop 4 via correlation identity (corr_identity: sum = aU*aA - cU*eA, pointwise 8-term ring identity, reflection reindexing), eA = 0 <-> RightCondition, parity lemma cU_odd for necessity; Lemma 3 via explicit 16-case array, Gram blocks by reindexing lemmas.
Attempts: each of ProdSign/Corr/GS written once; two fix cycles total (imports, sumT show, numeral lemmas).
