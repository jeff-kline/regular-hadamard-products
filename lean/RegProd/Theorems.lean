import RegProd.Statements

/-! Final theorems. -/

namespace RegProd

open Finset

/-- General product theorem, the reduction of Section 7 of the paper (Proposition 4 with
Lemma 3): a concentrated system at `t` and a right input at `r` give a regular Hadamard
matrix of order `4 (t r)²` with common sum `2 t r`. This is not Theorem 1 or Theorem 2:
those also need the constructions of the inputs (Lemma 6 and Section 7), which are not
formalized here. `RightCondition` is the paper's matrix form of condition (right). -/
theorem regular_of_product {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t r : ℕ) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hA : IsSign A) (hcard : Fintype.card G = r ^ 2)
    (hc : IsComplementary A) (hs : ∀ i, ∑ u : G, A u i = (r : ℤ))
    (hR : RightCondition A) :
    ∃ H : Matrix (Fin 4 × (V × G)) (Fin 4 × (V × G)) ℤ,
      IsRegularHadamard H (2 * (t : ℤ) * (r : ℤ)) := by
  have hs' := prodF_sign_and_sum t U hU A hA (r : ℤ) hs
  have hcomp := prodF_complementary_of_right t r U hU A hA hcard hc hs hR
  have hVc : Fintype.card V = t ^ 2 := by
    obtain ⟨_, h, _, _⟩ := id hU
    exact h
  have hcard' : Fintype.card (V × G) = (t * r) ^ 2 := by
    rw [Fintype.card_prod, hVc, hcard]
    ring
  obtain ⟨H, hH⟩ := gs_regular (t * r) hcard' (prodF U A) hs'.1 hcomp
    (fun i => by rw [hs'.2 i]; exact (Nat.cast_mul t r).symm)
  refine ⟨H, ?_⟩
  have e : (2 * ((t * r : ℕ) : ℤ)) = 2 * (t : ℤ) * (r : ℤ) := by
    rw [Nat.cast_mul]
    ring
  rw [← e]
  exact hH

end RegProd
