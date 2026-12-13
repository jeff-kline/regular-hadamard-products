# Release record

Current verdict: NOT YET ADMITTED

December 13, 2026. This is the local candidate for version 0.1.0 of *Regular Hadamard matrices from products of two prime powers*. Jeffery Kline's [public research standard](https://jeff-kline.github.io/posts/research-program/index.html) governs the release decision. Independent human expert review remains outstanding.

| Gate | Result | Evidence |
| --- | --- | --- |
| P1 · Prior work and attribution | PARTIAL | A bounded drafting-stage comparison covers the 2003 and 2007 product theorems, Seberry–Yamada chapter 7, Momihara–Xiang, Xia–Zuo–Xia–Seberry 2023 and the weak-amicability papers. Crnković's 2018 list was not openly accessible at the time of writing. The root agent's GitHub code searches of 2026-12-13 were cut short by the API rate limit. The pre-publication rescan is pending. [Prior work](audit/PRIOR-ART.md) · [Search log](audit/P1-SEARCH-LOG.md) |
| A1 · Claims and verification | PENDING | The proof, claims and citation audits have not run. [Audit ledger](audit/LEDGER.md) |
| R1 · Reproduction and archive | PARTIAL | `make verify` and the PDF reproduce in the working tree. Clean-extraction replay, public tag, archive byte comparison and DOI remain pending. [Verification](VERIFICATION.md) |

Obstacle: Xia, Xia and Seberry (2007, Section 4.2) list 209, 253, 437, 473, 649, 737, 817, 913 and 989 among the undetermined parameters below 1000. Their 2003 product theorems need a symmetric right input (Theorem 3) or a symmetric cross-term identity (Theorem 4); Proposition 11 shows that the right input of Theorem 1 satisfies neither. Reach: Theorem 9 applies the same left factor to the question of Xia, Seberry, Xia and Zhang (2013) about weakly amicable $T$-matrices at odd orders, checked by proof and by computation at orders 9, 121, 361 and 729. Theorem 2 applies to every concentrated system, including the eight-class systems at 23 and 311.

The intended repository is `jeff-kline/regular-hadamard-products`, private until the author decides otherwise. The planned archive route uses Zenodo's GitHub integration. The author controls repository visibility, public push, tag, release and any result-site update, and enables the integration in Zenodo. Admission requires a public archive with verified version metadata and file identity.
