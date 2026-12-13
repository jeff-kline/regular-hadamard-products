# R-03 report (Tier B: machinery, definitions, statements with sorry)

Model: Claude Sonnet 5.5 lane. CI runs used: 2 of 4 (Tier B total 2 of 20).
- 49119641080, commit 7d? (first R-03 commit), 4m24s, FAILED: Build.lean needed `noncomputable section` (Plane.expo is noncomputable). Plane files compiled.
- 49120132955, "Build.lean: noncomputable section", 4m12s, SUCCESS. Only warnings: `sorry` in TierB.lean, linter notes in copied files.

## Copied from PPS (J. Kline, v0.2.0, doi:10.5281/zenodo.25078834, GPL-3.0-only), credit header in each file
Namespace PPSq -> RegProd.Plane, imports adjusted, proofs unchanged, `section` wrappers added.
- `RegProd/Plane/Defs.lean`: Defs.lean lines 33-67 (gmul, gpow, det, eta, IsGen, Cmat, expo).
- `RegProd/Plane/Basic.lean`: Plane.lean + PlanePowers.lean in full (exists_isGen_plane, gpow_norm_plane, gpow_lines_plane, gpow_card_add_one_plane).
- `RegProd/Plane/LineSquare.lean`: LineSquare.lean in full (Cmat_mul_self_of_lines).
- `RegProd/Plane/Fourier.lean`: FourierCharacter.lean in full; FourierRays.lean up to fourier_ray_det (drops ray_gpow_blocks, ray_odd_blocks, fourier_ray_values and the EigenPeriod import); FourierInversion.lean: determinant_character_sum only.
Dropped: everything about Q(zeta), quaternions, Hmat, sigma. Hypothesis `card F % 4 = 3` of these lemmas follows from `card F % 8 = 3`.

## New definitions (RegProd/Build.lean)
`jidx i : Fin 4 := ⟨i % 4, _⟩`; `build z H Z x` (0 -> ∑_j H j k; else with r = expo z x, i = r % (q+1), n = r / (q+1): (-1)^(i/4) * (H (jidx i) k + (-1)^n * Z (jidx i) k)); `build2 z P M x` (0 -> (∑_j (P j k + M j k))/2; else (-1)^(i/4) * (if Even n then P else M)); tables `tabB tabT tabY tabX` (as in paper Section 5, `tab j k` = k-th entry of string j), `tabP = (tabY+tabX)/2`, `tabM = (tabY-tabX)/2`; `Afac z = build z tabB tabT`; `Ufac z = build2 z tabP tabM`; `Wfun z n = ∑ l<(q+1)/4, (-1)^l η(det((1,0), gpow z (n+4l)))`; `Kmat z i j = (-1)^i * (if i ≤ j then W(j-i) else -W(j+4-i))`; `fhat ψ f k d = ∑ y, (f y k : ℂ) * ψ (det y d)`.
Rationale for exponent form: z^(q+1) = c with η(c) = -1, so x = z^r = c^n z^i and η(c^n) = (-1)^n.

## Pinned statements (RegProd/TierB.lean), all `sorry` except the noted ones
- `lemma5_K (hq : card F % 8 = 3) (hz : Plane.IsGen z)`: Wfun z 0 = 0 ∧ Wfun z 3 = -Wfun z 1 ∧ Kmat z = !![0,a,b,-a; -a,0,-a,-b; -b,a,0,a; a,b,-a,0] ∧ (Kmat z)ᵀ * Kmat z = q • 1 ∧ 2a²+b² = q (a = Wfun z 1, b = Wfun z 2).
- `lemma5_fourier_zero`: fhat ψ (build z H Z) k 0 = q * ∑_j H j k.
- `lemma5_fourier`: for i : Fin (q+1), c : Fˣ, fhat ψ (build z H Z) k (c • gpow z i) = (-1)^(i/4) * (q * H (jidx i) k - η(c) * fourierGauss ψ * ∑_{i'} Kmat z (jidx i) i' * Z i' k). NOTE sign: the minus sign was fixed numerically (see below); with fhat using ψ(det y d).
- `right_input`: IsSign (Afac z) ∧ IsComplementary (Afac z) ∧ (∀ i, ∑ u, Afac z u i = q) ∧ RightCondition (Afac z).
- `concentrated_input`: IsConcentrated (card F) (Ufac z).
- `isRegularHadamard_reindex (e : ι ≃ κ) : IsRegularHadamard H s → IsRegularHadamard (Matrix.reindex e e H) s` (sorry; easy).
- `theorem1 (p r) (hp : IsPrimePow p) (hr : IsPrimePow r) (hp8 : p % 8 = 3) (hr8 : r % 8 = 3) : ∃ H : Matrix (Fin (4*(p*r)^2)) (Fin (4*(p*r)^2)) ℤ, IsRegularHadamard H ((2*p*r : ℕ) : ℤ)` (sorry).
- `theorem1_num` (order/sum as numerals N, s with N = 4(pr)², s = 2pr): PROVED from theorem1 (subst).
- `order_209, 473, 649, 737, 817, 913`: e.g. `∃ H : Matrix (Fin 174724) (Fin 174724) ℤ, IsRegularHadamard H 418`; proved from theorem1_num (norm_num primality/residues, exact_mod_cast); they depend on theorem1's sorry. Orders: 209=11·19 (174724), 473=11·43 (894916), 649=11·59 (1684804), 737=11·67, 817=19·43, 913=11·83.
All names added to `RegProdAudit.lean`: Tier A names still [propext, Classical.choice, Quot.sound]; copied Plane lemmas (Cmat_mul_self_of_lines, exists_isGen_plane, gpow_lines_plane, fourierGauss_sq, fourier_lines_zero/nonzero, determinant_character_sum, fourier_ray_det/cases/sum, fourier_exists_primitive, gpow_card_add_one_plane) clean; Tier B statements show sorryAx as expected.

## Numeric checks (venv python, q = 11 and 19; script scratchpad chk/tierb.py)
Tables: Y±X even entrywise, P, M signed coordinate vectors. Built A, U by brute force from the definitions (generator search, least exponent): A is ±1, sums q·1, complementary, RightCondition (sampled shifts); U concentrated at q (sums (q,0,0,0), correlation q²δ). W = [0,1,-3,-1] (q=11), [0,-3,1,3] (q=19); Kmat matches the displayed matrix, KᵀK = q·1, 2a²+b² = q. Fourier formula tested at random lines: the stated form with MINUS sign matched to 0.0, the plus sign failed (error ~20).

## Hypotheses/deviations
None added beyond `card F % 8 = 3` and `IsGen z`. `lemma5_fourier` requires `ψ.IsPrimitive`. Possible later adjustment: `build`/`build2` use `expo` (least exponent), so proofs must translate via z^(q+1)=c; `Wfun` uses ℕ-subtraction-free form in Kmat. Linter warnings in copied files left untouched.
