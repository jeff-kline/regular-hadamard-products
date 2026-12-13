# Prior art and priority checks

13 December 2026. The construction, its dependence on earlier product rules, and priority at individual orders are separate questions. This is a bounded review; novelty is qualified by the sources listed here.

## Historical comparison

In [Xia, Xia and Seberry (2007), §4.2](https://documents.uow.edu.au/~jennie/WEBPDF/2007_01.pdf), the list of at most 126 undetermined values $k<1000$ is indexed by $k$, where the matrix order is $4k^2$. The citation audit read the list from the page images (the PDF has no usable text layer) and confirmed the nine values below and 933. Each row was also checked computationally ([transcript](../evidence/products.txt)).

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

The six products 209, 473, 649, 737, 817 and 913 are all the products below 1000 of two distinct primes greater than 3 that are congruent to 3 modulo 8. The paper states that it believes the nine orders are new, on the basis recorded here.

[Crnković (2018)](https://doi.org/10.1016/j.disc.2017.09.020) gives two direct constructions with parameters $m$ and $m+1$, where $m\equiv 3\pmod 4$; the nine parameters are $1\pmod 4$, which excludes those two direct applications only. The author supplied the publisher PDF on 2026-12-13. Its Section 5 lists 111 values of $k<1000$ for which the existence of a regular Hadamard matrix of order $4k^2$ was still undetermined; all nine parameters (209, 253, 437, 473, 649, 737, 817, 913, 989) and 933 are on it (checked by script against the extracted list, 111 entries, sorted). The same section credits $k=311$ to Leung, Ma and Schmidt and settles $k=231$, 255, 399, 639, 651, 775, 799 and 987.

## Product theorems (theorem statements read)

- [Xia, Xia and Seberry (2003)](https://ajc.maths.uq.edu.au/pdf/27/ajc_v27_p263.pdf). Theorem 3 (p. 271) is stated for $k=tq$ with $q\equiv 1\pmod 4$ a prime power; its proof builds symmetric Williamson-type right inputs. Theorem 4 (p. 272) assumes (i) $\sum A_iA_i^{\mathsf T}=4q^2I$, (ii) $A_1A_2^{\mathsf T}+A_2A_1^{\mathsf T}+A_3A_4^{\mathsf T}+A_4A_3^{\mathsf T}=0$, (iii) the sums $q^3,q^3,q^3,-q^3$, and in the proof a symmetry condition on $A_iR_2$. Its right inputs come from Lemma 5 (primes $5\bmod 8$) and Proposition 6. The stated families are $k=q_1,q_2,q_1q_2,q_1q_4,q_2q_3N,q_3q_4N$ ($q_1\equiv 1\bmod 4$, $q_2\equiv 3\bmod 8$, $q_3\equiv 5\bmod 8$, $q_4\in\lbrace 7,23\rbrace$, $N=2^a3^bt^2$); none is a product of two prime powers congruent to 3 modulo 8 times a unit. The paper's Proposition 11 shows that the right factor of Lemma 6 fails the identity (ii) under every signed permutation, and Section 10 notes that it is not symmetric.
- [Xia, Xia and Seberry (2007)](https://documents.uow.edu.au/~jennie/WEBPDF/2007_01.pdf). Corollary 3 gives $7q_3$ with $q_3\equiv 3\pmod 8$; Theorem 4 combines symmetric supplementary difference sets, exhibited at 5 and 7, with $T$-matrices. No family has two prime factors congruent to 3 modulo 8. Since $311\equiv 7\pmod 8$ and 311 is on the 2007 list, neither $7\cdot 311$ nor $23\cdot 311$ lies in a stated family.
- [Xia, Xia, Seberry and Zuo (2005)](https://documents.uow.edu.au/~jennie/WEBPDF/2005_11.pdf), Theorem 7: $T$-matrices of order $q^2$ for $q\equiv 3\pmod 8$. The volume and pages (Australas. J. Combin. 32, 61–78) were not verified; the file read is a preprint.
- [Xia, Zuo, Xia and Seberry (2023)](https://ajc.maths.uq.edu.au/pdf/85/ajc_v85_p220.pdf), Theorem 3.2: supplementary difference sets at a single field $q\equiv 3\pmod 8$; the statement does not give the cross-correlation identity of the paper.
- [Cooper and Wallis (1972)](https://doi.org/10.1017/S0004972700045019) combine $T$-matrices with Williamson-type matrices; this is the block substitution of which Proposition 4 is a complex form. [Chowdhury (2015)](https://opus.uleth.ca/server/api/core/bitstreams/3d1a82fb-5e71-4ea5-ac7d-1eedbbafbedb/content), Theorem 6.6, attributes a circulant form to Seberry, Yamada and Turyn. Turyn (1974) and Craigen, Holzmann and Kharaghani (2002) were not openly accessible; a 2026 survey (arXiv 2610.27175) describes their complex-sequence constructions, which we did not compare at the level of statements. The constant row sums of the product are already present in the 2003 product theorems; the new parts are the identity admitting a non-symmetric right input and its necessity for odd $t>1$.
- [Seberry and Yamada (2020), chapter 7](https://doi.org/10.1002/9781119520252.ch7): Theorem 7.4 gives $2^a3^bm^2$, $a,b\in\lbrace 0,1\rbrace$, which misses the nine squarefree products. Only the chapter summary and indexed material were read.
- [Momihara and Xiang](https://doi.org/10.1016/j.ffa.2019.101601) recall McFarland's exclusion at prime parameters greater than three, which rules out a direct Turyn product of abelian Menon difference sets at these primes; it says nothing about other designs.
- The author's [prime-power-squares paper](https://doi.org/10.5281/zenodo.25078834) at $s=2$: whether it yields suitable block sums for the older transfer has not been compared.

## Weak amicability

[Holzmann and Kharaghani (2008)](https://doi.org/10.1002/jcd.20123) introduced weakly amicable $T$-matrices, found them at the odd orders up to 21 (as cited in the 2013 paper's Lemma 1) and conjectured them at all odd orders. [Xia, Seberry, Xia and Zhang (2013)](https://ajc.maths.uq.edu.au/pdf/55/ajc_v55_p121.pdf) give Definition 3 (the type 1 convention used in Theorem 9), Theorem 5 (the eight-variable design), examples at orders 9, 25 and 49 (Appendix), criteria over abelian groups (Theorem 8 and Corollary 2), and restate the conjecture after the Appendix. Searches for later work on weakly amicable $T$-matrices or infinite families of Plotkin arrays found nothing after 2013; web search does not cover the whole literature. Holzmann and Kharaghani's own text was not openly accessible, so whether their convention agrees exactly with Definition 3 was not checked.

## Recent public work

See the [search log](P1-SEARCH-LOG.md). Searches of 2026-12-12 and 2026-12-13 covered indexed GitHub repositories and code (partly rate-limited), Hexagon results for the main terms and the orders 174724, 256036 and 3912484, and web searches for regular Hadamard matrices at the nine parameters and for $k=pr$ with $p,r\equiv 3\pmod 8$. Hirasaka–Momihara–Suda (arXiv 1712.08984) and Leung–Momihara (arXiv 1809.05253) do not cover the nine parameters. No direct priority match was found. The pre-publication rescan of 2026-12-13 (GitHub code and repositories, Hexagon, aiXiv, arXiv, OpenAlex citers of the anchor papers, Zenodo) found no overlap; the closest items are listed in the search log. Crnković's 2018 list was then supplied by the author; all nine values, and 933, are on its list of 111 undetermined values. The full texts of Holzmann–Kharaghani 2008, Turyn 1974 and Craigen–Holzmann–Kharaghani 2002 were not openly accessible at the time of writing; the author accepted this gap on 2026-12-13.
