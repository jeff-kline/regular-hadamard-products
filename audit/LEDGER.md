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

## Pending before the candidate is frozen

1. Author approval of the abstract and README introduction.
2. Cold proof audit, priority order: Proposition 4 (both directions), Lemma 6 and the proof of Theorem 1, Theorem 9 and the design step, Lemma 5 (the Fourier calculation), Lemma 7, the right factors at 7 and 23 and for $r\equiv 1\pmod 4$ in Section 7, Proposition 11, Theorem 10.
3. Claims-consistency audit of README, abstract, introduction, Section 10 and this record.
4. Citation audit: theorem numbers and hypotheses in Xia–Xia–Seberry 2003 (Theorems 3 and 4, Proposition 5) and 2007 (Corollary 3, Section 4.2); Definitions 1 and 3, Theorem 5 and the Appendix of Xia–Seberry–Xia–Zhang 2013; Holzmann–Kharaghani 2008; Seberry–Yamada Theorem 7.4; Chowdhury Theorem 6.6; replace the comparison with abstracts in Section 10 by a comparison with the stated theorems.
5. Prior-art check of the product mechanism against Turyn 1974 and Craigen–Holzmann–Kharaghani 2002, and of Theorem 9 against work on Plotkin arrays after 2013.
6. Replay from a clean extraction of the candidate commit.
