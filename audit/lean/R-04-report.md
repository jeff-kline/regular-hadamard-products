# R-04 report (Lean prover lane)

Outcome: every `sorry` in `lean/RegProd/TierB.lean` is replaced by a proof. CI run 49124531238
(commit "R-04 run 3: KShape, Inputs, Inputs2; ...") built `RegProd` and ran `RegProdAudit.lean` with
no errors and no `sorry` warnings. Every audited declaration, including `theorem1` and
`order_209/473/649/737/817/913`, depends only on `[propext, Classical.choice, Quot.sound]`.
No `native_decide`.

## Declarations (TierB.lean)
Proved, none left as sorry or failing: `isRegularHadamard_reindex`, `theorem1`, `lemma5_K`,
`lemma5_fourier_zero`, `lemma5_fourier`, `right_input`, `concentrated_input`.
`theorem1_num` and `order_*` were already proved from `theorem1` and are now sorry-free.
Statements are unchanged. Only bodies and imports changed (`lemma5_K`, `right_input` and
`concentrated_input` call `*_proof` helpers).

## CI runs this round (3 of 8; Tier B total 5 of 20)
| run | commit | duration | outcome |
|---|---|---|---|
| 49123073255 | R-04 run 1 (Blocks..FieldAux, items 1-5) | 4m55s | fail: one error, `isRegularHadamard_reindex` Gram goal unsolved (all helper files compiled) |
| 49123908969 | R-04 run 2 (reindex fix, PlaneFourier) | 4m15s | fail: one error, `corr_of_flat` (`simpa` cast normal form); TierB compiled |
| 49124531238 | R-04 run 3 (KShape, Inputs, Inputs2, wiring) | 4m12s | success |

## Helper files (new, in `lean/RegProd/`, approx lines)
Blocks 107, Ray 91, Lines 144, KFacts 190, Fourier5 156, FieldAux 16, KShape 69 (K shape; body
moved from TierB to avoid an import cycle), PlaneFourier 217 (Fourier inversion, cross identity,
flat spectrum => delta correlation, Im = 0 => right condition, Gauss sum conj), Inputs 290
(build2 ray, two_Ufac, pair form, build_corr, build_right), Inputs2 132 (the two Lemma 6 inputs).
About 1410 lines.

## Fidelity notes
N1: `two_Ufac` proved in Inputs.lean and used for `concentrated_input`. N2: `Wfun_add_four` in
Lines.lean. N3: `fhat` docstring updated (docstring only). Edit to copied `Plane/Basic.lean`:
removed `private` from `gpow_blocks`, `rayPoint`, `rayPoint_injective`, `rayCoordinates_unique`.
The TierB header docstring still says "Proofs are sorry in R-03" (not edited).

## Tool-call counts
About 110 in total for R-04 across the pause and resume.
