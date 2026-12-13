# R-04 report (WORK IN PROGRESS, paused by owner request)

State: no CI run started in R-04 (0 of 8 used; Tier B total still 2 of 20). Nothing new pushed to `lean` except this report. Branch `lean` is unchanged at the R-03 state (all `sorry` bodies in `RegProd/TierB.lean` remain).

## Per-declaration status
All of `lemma5_K`, `lemma5_fourier_zero`, `lemma5_fourier`, `right_input`, `concentrated_input`, `isRegularHadamard_reindex`, `theorem1`: still `sorry`. `theorem1_num` and `order_*`: unchanged (proved modulo `theorem1`).

## Local work (committed on local branch `r04-wip`, NOT pushed, NOT compiled)
- `lean/RegProd/Blocks.lean`: `alt_sum_odd`, `BL1r`/`BL1` (sum over `Fin (4m)` split by `i/4` and `jidx i`), `BL_one`, `BL_count`, `alt_shift`. Never compiled; expect small errors.

## Plan worked out (not yet written as Lean), for resumption
1. Item 1 `isRegularHadamard_reindex`: entries by `h1 (e.symm i) (e.symm j)`; Gram via `Matrix.reindex_apply`, `Matrix.transpose_submatrix`, `Matrix.submatrix_mul_equiv H Hᵀ e.symm e.symm e.symm`, then `ext; simp [hc, Matrix.one_apply]`; sums via `Equiv.sum_comp e.symm`.
2. Item 2 `theorem1`: helper `exists_field_of_primePow` via `isPrimePow_nat_iff`, `GaloisField ℓ k`, `Fintype.ofFinite`, `GaloisField.card`; then `Plane.exists_isGen_plane`, `right_input`, `concentrated_input`, `regular_of_product`, `Fintype.equivFinOfCardEq` (card `4*(p*r)^2` by `Fintype.card_prod`), `isRegularHadamard_reindex`.
3. Ray lemma `build_ray`: for `i : Fin (q+1)`, `u : Fˣ`, `build z H Z (u • gpow z i) k = (-1)^(i/4) * (H (jidx i) k + η u * Z (jidx i) k)`. Proof: `expo_spec` (Nat.find_spec), `gpow z r = N^(r/(q+1)) • gpow z (r%(q+1))` (needs the private `gpow_blocks`, `rayPoint_injective`, `rayCoordinates_unique` of `Plane/Basic.lean` made non-private), uniqueness gives `r%(q+1)=i` and `u = N^n`, `η N = -1`.
4. `lemma5_fourier_zero` / `lemma5_fourier`: `Plane.fourier_ray_sum`, `build_ray`, `Plane.fourier_lines_zero` / `fourier_lines_nonzero` with `d_i = c * det(z^i, z^{i0})`, `fourier_ray_det` for `hd`; the sum `∑ η(d_i) B_i` via `BL1` with `g i = T(i,i0)`, `T a b = η(det(z^a, z^b))`, giving `-(-1)^(i0/4) η(c) ∑_j K(jidx i0, j) Z_j`.
5. K-matrix route avoiding the R matrix: `S(i,j) = ∑_{l<m} (-1)^l T(i, j+4l)`. Lemmas: `T(a,b+q+1) = -T(a,b)` (`gpow_add_scalar_period`, `η(N) = -1`), `T(a+1,b+1) = -T(a,b)` (`det(gmul x u, gmul y u) = N(u) det(x,y)`), `T(b,a) = -T(a,b)`; `S(i,j+4) = -S(i,j)` (`alt_shift`), `S(i+4,j+4) = S(i,j)`, hence `S(i+4,j) = -S(i,j)`, `S(i,j) = (-1)^(i/4) S(i%4,j)`; `Kmat z i j = S(i,j)` (case split `i ≤ j`); `Wfun_add_four` (N2). Skewness of K from `Q(h1,h2) = ∑∑ (-1)^{i'/4} h1 · T(i',i'') · (-1)^{i''/4} h2 = m ∑∑ h1 h2 S` (BL1 + `BL_count`) and antisymmetry of `T`; `(K²)_{00} = -q` from `Cmat_mul_self_of_lines` applied to the vector `v(i) = (-1)^{i/4}[jidx i = 0]`. Shape of K then follows from `Wfun 0 = 0`, `Wfun 3 = -Wfun 1`, and `KᵀK = q·1` by `ring` once `2a²+b² = q`.
6. Generic Fourier: inversion `fourier_inj` (from `determinant_character_sum`, `∑_d ψ(det u d) = q² [u=0]`), cross identity `conj(ĝ d) ĥ d = ∑_s C_gh(s) ψ(det s d)` (`AddChar.map_neg_eq_conj`), flat spectrum implies correlation delta, `Im = 0` implies RightCondition; norms via `G² = -q ⇒ conj G = -G`. Finite checks per row `j` with `2a²+b² = q`: `‖B_j‖² = 3`, `‖(KT)_j‖² = q`; for U use N1 (`2 * Ufac = build tabY tabX`) with `‖Y_j‖² = 2`, `‖(KX)_j‖² = 2q`. N3 docstring on `fhat` still to add (docstring only).

Tool-call count in R-04 so far: about 40 (reading Mathlib/PPS sources, one numeric re-check not needed).
