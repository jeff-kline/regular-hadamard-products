# Prior art and priority checks · working draft 2

12 December 2026. The construction, its dependence on earlier product rules, and priority at individual orders are separate questions. This is a bounded first pass. Individual priority remains open.

## Historical comparison

In [Xia, Xia and Seberry (2007), §4.2](https://documents.uow.edu.au/~jennie/WEBPDF/2007_01.pdf), the list is indexed by k, where the matrix order is 4k². Each row below was also checked computationally in verify_products.log.

| k | Factors | Order | On 2007 list | On 2018 list |
|---:|:---|---:|:---:|:---:|
| 209 | 11 × 19 | 174724 | yes | unchecked |
| 253 | 23 × 11 | 256036 | yes | unchecked |
| 437 | 23 × 19 | 763876 | yes | unchecked |
| 473 | 11 × 43 | 894916 | yes | unchecked |
| 649 | 11 × 59 | 1684804 | yes | unchecked |
| 737 | 11 × 67 | 2172676 | yes | unchecked |
| 817 | 19 × 43 | 2669956 | yes | unchecked |
| 913 | 11 × 83 | 3334276 | yes | unchecked |
| 989 | 23 × 43 | 3912484 | yes | unchecked |

[Crnković (2018)](https://doi.org/10.1016/j.disc.2017.09.020) gives two direct constructions with parameters m and m+1, where m is 3 modulo 4. The nine parameters are all 1 modulo 4. This excludes those two direct applications only. The [publisher page](https://www.sciencedirect.com/science/article/pii/S0012365X17303308) required human verification. The [933 paper](https://doi.org/10.5281/zenodo.24377124) and its audit record 933 explicitly. The audit does not reproduce the other 110 entries. To finish this check, compare each k with the printed list and record the page. For any missing k, identify the earlier construction. For any listed k, check subsequent work before claiming an order.

## Product comparison

- [Xia, Xia and Seberry (2003)](https://ajc.maths.uq.edu.au/pdf/27/ajc_v27_p263.pdf), Theorems 3 and 4. The right factor 1 modulo 4 in Theorem 2 is classical. Proposition 11 treats the symmetric cross terms for the specific four-class right input, including signed permutations. Other input choices and equivalence of the resulting matrices remain separate issues.
- [Xia, Xia, Seberry and Zuo (2005)](https://documents.uow.edu.au/~jennie/WEBPDF/2005_11.pdf), Theorem 7. Earlier T-matrices exist at q² for q congruent to 3 modulo 8. The 2007 paper already covers 7r for r in this class.
- [Chowdhury (2015)](https://opus.uleth.ca/server/api/core/bitstreams/3d1a82fb-5e71-4ea5-ac7d-1eedbbafbedb/content), Theorem 6.6. Older block substitution methods are relevant. The specific claim to examine is the single necessary and sufficient condition for the displayed formula at odd t > 1, together with explicit families satisfying it. A remaining comparison is whether the [author's earlier construction](https://hexagonmath.org/2612.01251v1) at s = 2 already yields suitable block sums for the older transfer and classical left factors.
- [Seberry and Yamada (2020), chapter 7](https://doi.org/10.1002/9781119520252.ch7). Checked the chapter summary and indexed material for Theorems 7.4 and 7.8. The forms 2^a 3^b m² with a,b in {0,1}, and m², miss these nine squarefree products of distinct primes greater than 3. Full chapter coverage remains unchecked.
- [Momihara and Xiang](https://doi.org/10.1016/j.ffa.2019.101601). The introduction recalls McFarland's exclusion at prime parameters greater than three. It rules out a direct Turyn product of two abelian Menon difference sets at these prime factors. The argument says nothing about general nonabelian designs.
- [Xia and coauthors (2021)](https://doi.org/10.1007/s41980-020-00402-9) was traced through the 933 work. Its period conditions still warrant direct comparison. [Xia, Zuo, Xia and Seberry (2023)](https://ajc.maths.uq.edu.au/pdf/85/ajc_v85_p220.pdf), Theorem 3.2, supplies supplementary difference sets for a single field. The statement alone does not establish the additional cross-correlation identity.

## Weak amicability

[Holzmann and Kharaghani](https://doi.org/10.1002/jcd.20123) introduced the condition. [Xia, Seberry, Xia and Zhang (2013)](https://ajc.maths.uq.edu.au/pdf/55/ajc_v55_p121.pdf), Definition 3, Theorem 5 and Appendix, give the relevant convention, the design construction and examples of orders 9, 25 and 49. Theorem 9 addresses the abelian type 1 setting at the odd squares q², q congruent to 3 modulo 8. Priority for this family and its design parameters requires separate review. No assertion is made for all odd orders or for cyclic development.

## Recent public work

Bounded searches of indexed GitHub and Hexagon results used combinations of regular Hadamard matrices, Menon, products, 933, 209 and 253. Other queries included 174724, 256036, 3912484 and weakly amicable T-matrices. Results included the [GitHub topic page](https://github.com/topics/hadamard-matrices) and the earlier Hexagon paper linked above. No direct priority match was established in the results examined. This search did not cover all repository code, unindexed papers or all nine orders individually. Repeat the searches by k, order and design parameters before release.
