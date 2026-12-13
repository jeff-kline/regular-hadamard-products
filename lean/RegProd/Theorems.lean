import RegProd.Statements

/-! Final theorems. -/

namespace RegProd

open Finset

/-- Product theorem: a concentrated system at `t` and a right input at `r` give a
regular Hadamard matrix of order `4 (t r)²` with common sum `2 t r`. -/
theorem regular_of_product {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t r : ℕ) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hA : IsSign A) (hcard : Fintype.card G = r ^ 2)
    (hc : IsComplementary A) (hs : ∀ i, ∑ u : G, A u i = (r : ℤ))
    (hR : RightCondition A) :
    ∃ H : Matrix (Fin 4 × (V × G)) (Fin 4 × (V × G)) ℤ,
      IsRegularHadamard H (2 * (t : ℤ) * (r : ℤ)) := by
  sorry

end RegProd
