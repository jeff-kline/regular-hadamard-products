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

## Final checks before publication, 13 December 2026

| Check | Who | Outcome | Disposition |
| --- | --- | --- | --- |
| Claims re-check of the integrated text | Claude Sonnet, fresh context | All numbers, lists, quantifiers, cross-references and status records consistent. Wording: Holzmann–Kharaghani "up to 21" lacked its secondary source; two Crnković sentences disagreed with "not available to us"; README "(Theorem 3)" did not say whose; one unqualified "What is new here" | Applied: cite the 2013 paper's Lemma 1; Crnković sentences aligned; "their Theorem 3/4 of Xia, Xia and Seberry"; "as far as we know". Not applied: the abstract's Theorem 2 omits the classical case $r\equiv1\pmod 4$ (understatement, approved abstract) |
| Pre-publication prior-art rescan | Root agent (GitHub); Claude Sonnet, fresh context (web) | No overlap found; see [search log](P1-SEARCH-LOG.md) | Crnković 2018 list still inaccessible |
| Clean-extraction replay of e41ef20 | Root agent | `make verify`: periods, products, design, tables MATCH (24 s); `make paper` twice: PDF identical to the recorded hash | Pass |

Crnković's 2018 list: the author supplied the PDF; all nine parameters and 933 are among its 111 undetermined values (Section 5). Paper Sections 1 and 11, the README and the prior-art record updated.
| Lean formalization merged for version 1.0.0 | Root agent (Claude Opus); prover Claude Sonnet; statement reviews Claude Opus, fresh context | Theorem 1, Lemmas 3, 5 ($h=4$), 6, Proposition 4 both directions, the Section 7 reduction, six orders; no placeholders; 42 declarations on standard axioms only (run 49124531238). Both statement reviews PASS WITH NOTES, no required change | Author chose one version 1.0.0 bundling paper and Lean (2026-12-13); Role of AI and paper Section 12 updated |
| P1 gap | Author | Holzmann–Kharaghani 2008 full text, Turyn 1974 and Craigen–Holzmann–Kharaghani 2002 not openly accessible | Author accepted the gap, 2026-12-13 |
| Claims check of the Lean text of version 1.0.0 | Claude Sonnet, fresh context | No false claim; theorem1 hypotheses and conclusion, six orders, proof routes and axiom report confirmed. Two scope imprecisions in Section 12 and the READMEs (Lemma 5 sign convention and Gauss-sum facts; Theorem 2 not stated in Lean); nits: matrix form of (right) in the README bullet, a relative path. Declined: "every formal theorem" is exact because CI rejects any axiom, sorry or native_decide in the source; the Role of AI wording is the standard text | Version 1.0.1 corrects both imprecisions and the two nits (author chose a patch release, 2026-12-13) |
