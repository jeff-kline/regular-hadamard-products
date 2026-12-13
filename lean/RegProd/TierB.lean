import RegProd.Build
import RegProd.Theorems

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
  sorry

/-- Lemma 5 (Fourier transform of `build`), frequency zero. -/
theorem lemma5_fourier_zero (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (H Z : Fin 4 → Fin 4 → ℤ) (k : Fin 4) :
    fhat ψ (build z H Z) k 0 = (Fintype.card F : ℂ) * ((∑ j, H j k : ℤ) : ℂ) := by
  sorry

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
  sorry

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
  sorry

/-- Theorem 1: a regular Hadamard matrix of order `4 (p r)²` and common row sum `2 p r`
for prime powers `p, r ≡ 3 (mod 8)`. -/
theorem theorem1 (p r : ℕ) (hp : IsPrimePow p) (hr : IsPrimePow r)
    (hp8 : p % 8 = 3) (hr8 : r % 8 = 3) :
    ∃ H : Matrix (Fin (4 * (p * r) ^ 2)) (Fin (4 * (p * r) ^ 2)) ℤ,
      IsRegularHadamard H ((2 * p * r : ℕ) : ℤ) := by
  sorry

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
