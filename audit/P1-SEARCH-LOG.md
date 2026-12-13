# Prior-art search log

## Root agent, 2026-12-13 (UTC)

| Search | Result |
| --- | --- |
| `gh search code` "regular Hadamard" Menon product | no results |
| `gh search code` "regular Hadamard" Xia Seberry | no results |
| `gh search code` Menon 209 hadamard | no results |
| `gh search code` "weak amicable" T-matrices | no results |
| `gh search code` "Plotkin array" | no results |
| `gh search code` Plotkin Kharaghani orthogonal design | no results |
| `gh search code` "concentrated" T-matrices hadamard | no results |
| `gh search code` "4k^2" regular hadamard | no results |
| `gh search code` hadamard Xia (control) | results returned; the search worked |
| `gh search code` Plotkin hadamard | no results |
| `gh search code` Kharaghani amicable; Menon regular hadamard; Xia Seberry regular | NOT PERFORMED (API rate limit) |
| `gh search repos` regular hadamard | jeff-kline/regular-hadamard-933 (predecessor); yspennstate/regular-simplex-cube-excess (regular simplices and the excess, Zenodo 10.5281/zenodo.24804857; not a construction of new orders); teobanica/020 (order 11 report); one unrelated |
| `gh search repos` menon hadamard; plotkin array; menon design | no results |
| `gh search repos` orthogonal designs | pjritee/OD_Designs (designs of orders 24 and 32 from Seberry's book appendices; no Plotkin arrays of order $8q^2$); two unrelated |
| `gh search repos` T-matrices | unrelated |

The drafting-stage searches are recorded in [PRIOR-ART.md](PRIOR-ART.md).

## Pre-publication rescan, 2026-12-13 (UTC)

### Root agent: GitHub

| Search | Result |
| --- | --- |
| `gh search code` Kharaghani amicable | vatskishan03/Hadamard (ordinary and complex Hadamard matrices; its N = 209 entry is complex order 418, not a regular matrix of order $4\cdot209^2$); sagemath; qbi/uni-skripte; google-deepmind/formal-papers-2024 (arXiv 2412.16579); JD-Jones-ASES/Hadamard-T (thirteen ordinary Hadamard orders from Cati–Pasechnik Table 4 by the Cooper–Wallis product). None concerns regular matrices of order $4k^2$ at the nine parameters, weakly amicable $T$-matrices or Plotkin arrays |
| `gh search code` Menon regular hadamard | unrelated (word lists, paper lists) |
| `gh search code` Xia Seberry regular | unrelated; vatskishan03/Hadamard as above |
| `gh search code` "Holzmann Kharaghani" | spartacus242/frontier-knowledge record UQ-20261028-05 (Williamson quadruples at odd orders); unrelated |
| `gh search code` "weakly amicable" | no results |
| `gh search code` "Plotkin" "orthogonal design" | bibliographies and paper lists; unrelated |
| `gh search code` hadamard "Cooper Wallis" | cran/HadamardR; unrelated |
| `gh search code` "regular Hadamard" 4p^2 | elder-plinius/V3R1T4S record table "regular Hadamard matrix of order $4u^2$ with $u=47$, the first unknown order" (open as of 2026-10-30, citing arXiv 2203.16439; $u=47$ is not among the nine parameters); google-deepmind/formal-papers `CrnkovicRegular.lean` (a formalization of Crnković's constructions, which start from skew-incidence designs; no list of unresolved parameters); rom1504/math (bent-function sources); unrelated |
| `gh search code` hadamard 174724; hadamard 3912484 | unrelated numeric matches |
| `gh search code` hadamard Xia undetermined | unrelated |
| `gh search code` "Menon" "difference set" hadamard | google-deepmind/formal-papers (Menon difference sets); paulklemstine/Lean; 0thernes/unsolved-mathematics; elder-plinius record tables. None constructs the nine orders |
| `gh search code` hadamard Xia (control) | results returned; the search worked |
| `gh search repos` regular hadamard | the predecessor and this repository; yspennstate/regular-simplex-cube-excess (below); teobanica/002 and 020 (regular complex Hadamard matrices of orders 7, 8 and 11); unrelated |
| `gh search repos` menon hadamard; plotkin; T-matrices | no relevant results |
| `gh search repos` amicable hadamard | penguian/Hadamard-fractious (2015, Clifford algebras and amicability); unrelated |
| `gh search repos` orthogonal designs hadamard | pjritee/OD_Designs (designs of orders 24 and 32) |
| `gh search repos` hadamard, updated after 2026-11-01 | no repository on regular Hadamard matrices of order $4k^2$, weak amicability or Plotkin arrays |

### Process-separated web scan (Claude Sonnet, fresh context)

| Source | Query | Result |
| --- | --- | --- |
| Hexagon RSS | `https://hexagonmath.org/rss/all` | 50 newest items (all 2026-12-13) screened; nothing relevant. A 50-item window, not the archive |
| Hexagon search | `search?q=Hadamard` | Kolpakov, Banica, Egan–Kotsireas–London–Ó Catháin and Kline items; no overlap |
| Hexagon search | Menon; regular Hadamard; T-matrices; orthogonal design; Plotkin; amicable; Goethals | NOT PERFORMED (pages returned, results not parsed); covered by the aiXiv queries, which share identifiers |
| aiXiv | frontier API: regular Hadamard; Menon Hadamard; Hadamard matrix; Plotkin array; weakly amicable T-matrices; orthogonal design; Goethals-Seidel; Williamson; Butson; papers API: Hadamard | No item on regular matrices of order $4m^2$, amicable $T$-matrices or Plotkin arrays. Closest: 2611.03549 (Kolpakov, 2026-11-29: a $T$-matrix system of length 631 giving orders $1262(q+1)q^r$ and $631(q+1)$), 2610.02075 (survey of open Hadamard orders) |
| arXiv API | all:"regular Hadamard"; all:Menon AND all:Hadamard; all:"Plotkin array"; all:amicable AND all:"T-matrices"; all:"orthogonal design" AND all:Hadamard (newest first) | Closest: 2508.17141 (Đoković, symmetric Hadamard matrices of order $q(1+q)$, $q\equiv3\pmod 8$; not regular, not order $4m^2$). Nothing on the topic from November–December 2026 |
| OpenAlex citers | Holzmann–Kharaghani (3 citers), Crnković 2018 (2), Xia–Xia–Seberry 2021 (1), Xia–Xia–Seberry 2003 (12) | No citer constructs the nine orders, products of two primes congruent to 3 modulo 8, or infinite families of weakly amicable $T$-matrices or Plotkin arrays. OpenAlex coverage is incomplete |
| Zenodo | "regular Hadamard"; Menon Hadamard (25 newest of 4304); "Plotkin array" | Shmalo, 10.5281/zenodo.24804857 (2026-12-04): a norm characterization of regular Hadamard matrices of order $4u^2$, with existence when a Hadamard matrix of order $2u$ exists, which needs $u$ even; no construction for odd $u$. Banica records on regular complex matrices. Older Menon records NOT SCREENED |
| Crnković 2018 full text | Semantic Scholar open-access link; ScienceDirect PDF; CroRIS record | NOT PERFORMED by the scan (HTTP 403, no repository copy). The author then supplied the publisher PDF: all nine parameters are among the 111 undetermined values of its Section 5 |

No work found in these searches constructs a regular Hadamard matrix of order $4k^2$ for any of the nine parameters, or states Theorem 1, Proposition 4 or Theorem 9.
