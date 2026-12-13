# Audit ledger

Reviews are process-separated AI reviews, not independent expert peer review. Findings and dispositions are recorded here.

## Drafting workspace, 12 December 2026

| Review | Scope | Outcome |
| --- | --- | --- |
| Root-agent read of draft 1 | Whole manuscript, replay of the four scripts | Scripts reproduced their logs byte for byte. Raised: the second multiplier is supported by finitely many certified primes; the comparison relied on abstracts; the 2018 list was unchecked; the Wallis–Whiteman comparison was of low weight; the key identity in Theorem 1 was checked by computation only |
| Root-agent read of draft 2 | Whole manuscript, replay of the three scripts | Scripts reproduced their logs. Proposition 4 checked by hand in both directions. Raised: the left factor of Theorem 1 can be the Xia–Xia system, so the new ingredient is the right factor; the product with complex complementary pairs and $T$-matrices may be classical (Turyn 1974; Craigen, Holzmann and Kharaghani 2002; recalled, not checked); Theorem 9 gives Plotkin arrays; Section 10 still compares parameters with the abstracts of the 2003 and 2007 papers |

## Release candidate, 13 December 2026

| Check | Outcome |
| --- | --- |
| `make verify` (Python 3.9.6, NumPy 2.0.2, Apple clang 21) | All four transcripts MATCH, about 20 s |
| `make paper` twice | Byte-identical PDF; fonts all Type 1; author name, ligatures and accented names extract; title block centred |
| GitHub rendering of README | 68 of 68 inline math spans typeset |
| Root-agent GitHub prior-art searches | Partial; see [search log](P1-SEARCH-LOG.md) |
| Release edits to the paper | Version 0.1.0 and date on the title page and in the header and footer; standard Role of AI section; abstract revised (pending author approval) |

## Process-separated audits, 13 December 2026

| Audit | Model | Outcome | Disposition |
| --- | --- | --- | --- |
| Cold proof audit of the whole paper | Claude Opus, fresh context, own finite-field code | No errors. Every proof re-derived by hand or with sympy; products checked at eleven small pairs, full matrices at orders 324 and 1764, Theorem 9 design assembled at order 72. Gaps: the signed cyclic shift in the proof of Theorem 2 was undefined; Proposition 11 named "the four functions of Lemma 6" where it treats only the right factor; Theorem 10 rests on Corollary 8 of the 933 paper. Unchecked: the row 63258551 (too slow), the source conventions of Holzmann and Kharaghani | Shift defined and Proposition 11 scoped. Theorem 10: the map $(a,b,c,d)\mapsto(d,c,b,a)$ sends the norm equation and $Q$ to equations (norm) and (relative) of the 933 paper and $P$ to minus its equation (fixedword), so its Corollary 8 applies as cited |
| Citation and prior-art audit | Claude Sonnet, fresh context | Section 10's separation survives the theorem statements of the 2003 and 2007 papers; all nine values and 933 are on the 2007 list. Errors: "amicability with a matching [Definition 1]" (the definition has no matching); the odd-order question is Holzmann and Kharaghani's conjecture; Theorem 4's hypotheses incomplete in Section 10; the prior-art record misnamed the 2003 Proposition 11 and cited a nonexistent Theorem 9 of the 2013 paper. Mechanism: Cooper–Wallis 1972 block substitution; constant row sums already in the 2003 theorems. No later infinite family of weakly amicable $T$-matrices found | All fixed in the paper and in PRIOR-ART.md; Cooper–Wallis cited; the "abstracts" comparison replaced by a comparison with the stated theorems |
| Claims-consistency audit | Claude Sonnet, fresh context | All numbers recomputed correct. Error: the abstract and README dropped "prime power" from the values of $r$ in Theorem 2. Overclaims: Proposition 11 credited with the symmetry argument; Theorem 9's scope missing from the README. Inconsistencies: the "abstracts" comparison, process wording in records, a stale filename and Hexagon link in PRIOR-ART.md, the Makefile section number | Abstract fix approved by the author and applied; the rest fixed. The Holzmann–Kharaghani attribution of odd orders up to 21 is kept, on the 2013 paper's Lemma 1 |

The author then approved a statement in the abstract and introduction that the nine orders are believed new, qualified by the sources searched.

## Pending before the candidate is frozen

1. Final claims re-check of the integrated text (abstract, introduction, README, Section 10, Section 11).
2. Pre-publication prior-art rescan, including the rate-limited GitHub searches and Hexagon, aiXiv and arXiv listings.
3. Replay from a clean extraction of the candidate commit.
