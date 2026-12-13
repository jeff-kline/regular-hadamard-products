# R-02 report (INTERIM, run in progress at handback)

No statement or definition text changed (only `sorry` bodies replaced, imports added).
New helper files: Reidx, ProdSign, Corr, GS (lean/RegProd/).

CI runs (2 of 8 used):
- 49115207662, commit "R-02: proofs for Instance3, ...", 3m40s, FAILURE. Causes: missing imports (Fin.sum_univ_four needs Mathlib.Algebra.BigOperators.Fin; linear_combination needs Mathlib.Tactic) and one wrong `show` in GS.sumT. ProdSign.lean and Reidx.lean showed no errors; Instance3/Statements/Theorems were not reached (blocked by Corr/GS failures).
- 49115619206, commit "R-02: add Mathlib.Tactic and BigOperators.Fin imports, fix sumT", result pending when handed back.

Per-declaration status: all written, none yet confirmed compiling except ProdSign/Reidx (no errors in run 1). Unverified: Corr (correlation identity, Prop 4 both directions, parity), GS (Lemma 3), Statements bodies, Theorems, Instance3 (decide +kernel, instance3_regular).
Numerics (system-independent, venv Python): q3 data satisfies all hypotheses; the identity sum = aU*aA - cU*eA, the pointwise 8-term decomposition, and the GS array (order 36 regular, sums 6) all checked.
