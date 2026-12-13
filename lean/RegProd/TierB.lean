import RegProd.Build
import RegProd.Theorems
import RegProd.Fourier5
import RegProd.FieldAux

/-! Tier B pinned statements (Lemmas 5 and 6 and Theorem 1). Proofs are `sorry` in R-03. -/

namespace RegProd

section Lemmas

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Lemma 5 (matrix `K`): `W 0 = 0`, `W 3 = -W 1`, `K` has the displayed shape, `KᵀK = q 1`
and hence `2a² + b² = q`. -/
theorem lemma5_K (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z) :
    Wfun z 0 = 0 ∧ Wfun z 3 = -Wfun z 1 ∧
    Kmat z = !![0, Wfun z 1, Wfun z 2, -Wfun z 1;
                -Wfun z 1, 0, -Wfun z 1, -Wfun z 2;
                -Wfun z 2, Wfun z 1, 0, Wfun z 1;
                Wfun z 1, Wfun z 2, -Wfun z 1, 0] ∧
    (Kmat z).transpose * Kmat z = (Fintype.card F : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) ∧
    2 * Wfun z 1 ^ 2 + Wfun z 2 ^ 2 = (Fintype.card F : ℤ) := by
  have hskew : ∀ a b : Fin 4, Kmat z a b = - Kmat z b a := K_skew hq hz
  have e00 : Kmat z 0 0 = Wfun z 0 := by
    first
      | (simp [Kmat]; done)
      | (show (-1 : ℤ) ^ 0 * (if 0 ≤ 0 then Wfun z (0 - 0) else -Wfun z (0 + 4 - 0)) = _; norm_num)
  have hW0 : Wfun z 0 = 0 := by
    have h := hskew 0 0
    rw [e00] at h
    linarith
  have e03 : Kmat z 0 3 = Wfun z 3 := by
    first
      | (simp [Kmat]; done)
      | (show (-1 : ℤ) ^ 0 * (if 0 ≤ 3 then Wfun z (3 - 0) else -Wfun z (3 + 4 - 0)) = _; norm_num)
  have e30 : Kmat z 3 0 = Wfun z 1 := by
    first
      | (simp [Kmat]; done)
      | (show (-1 : ℤ) ^ 3 * (if 3 ≤ 0 then Wfun z (0 - 3) else -Wfun z (0 + 4 - 3)) = _; norm_num)
  have hW3 : Wfun z 3 = -Wfun z 1 := by
    have h := hskew 0 3
    rw [e03, e30] at h
    exact h
  have hshape : Kmat z = !![0, Wfun z 1, Wfun z 2, -Wfun z 1;
                -Wfun z 1, 0, -Wfun z 1, -Wfun z 2;
                -Wfun z 2, Wfun z 1, 0, Wfun z 1;
                Wfun z 1, Wfun z 2, -Wfun z 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      first
        | (simp [Kmat, hW0, hW3]; done)
        | (simp [Kmat, hW0, hW3]; ring1)
        | (simp [Kmat, hW0, hW3]; linarith)
  have hq2 : 2 * Wfun z 1 ^ 2 + Wfun z 2 ^ 2 = (Fintype.card F : ℤ) := by
    have h := K_sq00 hq hz
    rw [Fin.sum_univ_four, hshape] at h
    simp at h
    nlinarith [h]
  refine ⟨hW0, hW3, hshape, ?_, hq2⟩
  rw [hshape]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
    first
      | ring1
      | linear_combination hq2
      | nlinarith [hq2]

/-- Lemma 5 (Fourier transform of `build`), frequency zero. -/
theorem lemma5_fourier_zero (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (H Z : Fin 4 → Fin 4 → ℤ) (k : Fin 4) :
    fhat ψ (build z H Z) k 0 = (Fintype.card F : ℂ) * ((∑ j, H j k : ℤ) : ℂ) := by
  exact lemma5_fourier_zero_proof hq hz ψ hψ H Z k

/-- Lemma 5 (Fourier transform of `build`), frequency `d = c • z^i`, `c ≠ 0`, `i = j + 4 ℓ`:
`f̂_k(d) = (-1)^ℓ (q H_j(k) - η(c) G (K Z)_j(k))`, `G = ∑_t η(t) ψ(t)` (`Plane.fourierGauss ψ`).
The sign was checked numerically at `q = 11, 19`. -/
theorem lemma5_fourier (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (H Z : Fin 4 → Fin 4 → ℤ) (k : Fin 4)
    (i : Fin (Fintype.card F + 1)) (c : Fˣ) :
    fhat ψ (build z H Z) k ((c : F) • Plane.gpow z i) =
      (-1 : ℂ) ^ ((i : ℕ) / 4) *
        ((Fintype.card F : ℂ) * (H (jidx i) k : ℂ) -
          (Plane.eta (c : F) : ℂ) * Plane.fourierGauss ψ *
            ((∑ i' : Fin 4, Kmat z (jidx i) i' * Z i' k : ℤ) : ℂ)) := by
  exact lemma5_fourier_proof hq hz ψ hψ H Z k i c

/-- Lemma 6, right factor: `A = build (B, T)` is a complementary sign quadruple with all
sums `q` satisfying the right condition. -/
theorem right_input (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z) :
    IsSign (Afac z) ∧ IsComplementary (Afac z) ∧
    (∀ i, ∑ u, Afac z u i = (Fintype.card F : ℤ)) ∧ RightCondition (Afac z) := by
  sorry

/-- Lemma 6, left factor: `U` is a concentrated system at `q`. -/
theorem concentrated_input (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z) :
    IsConcentrated (Fintype.card F) (Ufac z) := by
  sorry

end Lemmas

/-- `IsRegularHadamard` is invariant under reindexing by an equivalence. -/
theorem isRegularHadamard_reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : ι ≃ κ) (H : Matrix ι ι ℤ) (s : ℤ) (h : IsRegularHadamard H s) :
    IsRegularHadamard (Matrix.reindex e e H) s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc : Fintype.card κ = Fintype.card ι := (Fintype.card_congr e).symm
  refine ⟨fun i j => h1 (e.symm i) (e.symm j), ?_, fun i => ?_, fun j => ?_⟩
  · have hg : Matrix.reindex e e H * (Matrix.reindex e e H).transpose =
        (H * H.transpose).submatrix e.symm e.symm := by
      rw [Matrix.reindex_apply, Matrix.transpose_submatrix]
      exact Matrix.submatrix_mul_equiv H H.transpose e.symm e.symm e.symm
    rw [hg, h2]
    ext a b
    have hab : e.symm a = e.symm b ↔ a = b := e.symm.injective.eq_iff
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hc, hab]
  · show ∑ j, H (e.symm i) (e.symm j) = s
    exact (Equiv.sum_comp e.symm (fun j => H (e.symm i) j)).trans (h3 _)
  · show ∑ i, H (e.symm i) (e.symm j) = s
    exact (Equiv.sum_comp e.symm (fun i => H i (e.symm j))).trans (h4 _)

/-- Theorem 1: a regular Hadamard matrix of order `4 (p r)²` and common row sum `2 p r`
for prime powers `p, r ≡ 3 (mod 8)`. -/
theorem theorem1 (p r : ℕ) (hp : IsPrimePow p) (hr : IsPrimePow r)
    (hp8 : p % 8 = 3) (hr8 : r % 8 = 3) :
    ∃ H : Matrix (Fin (4 * (p * r) ^ 2)) (Fin (4 * (p * r) ^ 2)) ℤ,
      IsRegularHadamard H ((2 * p * r : ℕ) : ℤ) := by
  classical
  obtain ⟨F, _iF, _fF, hF⟩ := exists_field_of_primePow p hp
  obtain ⟨F', _iF', _fF', hF'⟩ := exists_field_of_primePow r hr
  have hq : Fintype.card F % 8 = 3 := by rw [hF]; exact hp8
  have hq' : Fintype.card F' % 8 = 3 := by rw [hF']; exact hr8
  obtain ⟨z, hz⟩ := Plane.exists_isGen_plane (F := F) (by omega)
  obtain ⟨z', hz'⟩ := Plane.exists_isGen_plane (F := F') (by omega)
  obtain ⟨hsign, hcompl, hsums, hR⟩ := right_input (F := F') hq' hz'
  have hU := concentrated_input (F := F) hq hz
  have hcard : Fintype.card (F' × F') = (Fintype.card F') ^ 2 := by
    rw [Fintype.card_prod]; ring
  obtain ⟨H0, hH0⟩ := regular_of_product (V := F × F) (G := F' × F') (Fintype.card F)
    (Fintype.card F') (Ufac z) hU (Afac z') hsign hcard hcompl hsums hR
  have hcard4 : Fintype.card (Fin 4 × ((F × F) × (F' × F'))) = 4 * (p * r) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin, hF, hF']
    ring
  let e := Fintype.equivFinOfCardEq hcard4
  refine ⟨Matrix.reindex e e H0, ?_⟩
  have hs : (((2 * p * r : ℕ)) : ℤ) = 2 * (Fintype.card F : ℤ) * (Fintype.card F' : ℤ) := by
    rw [hF, hF']; push_cast; ring
  rw [hs]
  exact isRegularHadamard_reindex e H0 _ hH0

/-- `theorem1` with the order and the row sum as numerals. -/
theorem theorem1_num (p r N s : ℕ) (hp : IsPrimePow p) (hr : IsPrimePow r)
    (hp8 : p % 8 = 3) (hr8 : r % 8 = 3) (hN : N = 4 * (p * r) ^ 2) (hs : s = 2 * p * r) :
    ∃ H : Matrix (Fin N) (Fin N) ℤ, IsRegularHadamard H (s : ℤ) := by
  subst hN hs
  exact theorem1 p r hp hr hp8 hr8

theorem order_209 : ∃ H : Matrix (Fin 174724) (Fin 174724) ℤ, IsRegularHadamard H 418 := by
  have h := theorem1_num 11 19 174724 418 (by norm_num : Nat.Prime 11).isPrimePow
    (by norm_num : Nat.Prime 19).isPrimePow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast h

theorem order_473 : ∃ H : Matrix (Fin 894916) (Fin 894916) ℤ, IsRegularHadamard H 946 := by
  have h := theorem1_num 11 43 894916 946 (by norm_num : Nat.Prime 11).isPrimePow
    (by norm_num : Nat.Prime 43).isPrimePow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast h

theorem order_649 : ∃ H : Matrix (Fin 1684804) (Fin 1684804) ℤ, IsRegularHadamard H 1298 := by
  have h := theorem1_num 11 59 1684804 1298 (by norm_num : Nat.Prime 11).isPrimePow
    (by norm_num : Nat.Prime 59).isPrimePow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast h

theorem order_737 : ∃ H : Matrix (Fin 2172676) (Fin 2172676) ℤ, IsRegularHadamard H 1474 := by
  have h := theorem1_num 11 67 2172676 1474 (by norm_num : Nat.Prime 11).isPrimePow
    (by norm_num : Nat.Prime 67).isPrimePow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast h

theorem order_817 : ∃ H : Matrix (Fin 2669956) (Fin 2669956) ℤ, IsRegularHadamard H 1634 := by
  have h := theorem1_num 19 43 2669956 1634 (by norm_num : Nat.Prime 19).isPrimePow
    (by norm_num : Nat.Prime 43).isPrimePow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast h

theorem order_913 : ∃ H : Matrix (Fin 3334276) (Fin 3334276) ℤ, IsRegularHadamard H 1826 := by
  have h := theorem1_num 11 83 3334276 1826 (by norm_num : Nat.Prime 11).isPrimePow
    (by norm_num : Nat.Prime 83).isPrimePow (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact_mod_cast h

end RegProd
