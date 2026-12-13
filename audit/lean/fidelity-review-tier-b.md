# Lean statement-fidelity audit, Tier B, 13 December 2026

Auditor: Claude Opus, fresh context, read-only (process-separated AI review). Scope: lean/RegProd/Build.lean and TierB.lean at branch `lean` 423400f (R-03, proofs `sorry`), with Defs.lean and Plane/Defs.lean. Verdict: PASS WITH NOTES; no required changes.

Every definition (data tables entry by entry, build, build2, Afac, Ufac, Wfun, Kmat, fhat) and every pinned statement (lemma5_K, lemma5_fourier_zero, lemma5_fourier, right_input, concentrated_input, theorem1, theorem1_num, order_209 … order_913) marked EQUAL; IsGen z is stronger than the paper's generator condition (only weakens the lemmas) and is satisfiable (exists_isGen_plane). The minus sign in lemma5_fourier is the correct translation of the paper's frequency convention (det(y, c z^i) = −c det(z^i, y), η(−1) = −1). A literal Python transcription of the Lean definitions confirmed every pinned conclusion at q = 3, 11, 19 with three generators each (prime fields only).

Notes: N1 prove 2·Ufac = build tabY tabX as a helper (passed to the prover); N2 W(n+4) = −W(n) not pinned; N3 fhat docstring should state the reversed pairing (passed to the prover); N4 Lemma 5 side claims live in supporting lemmas.
