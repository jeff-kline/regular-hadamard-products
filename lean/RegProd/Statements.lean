import RegProd.Defs
import RegProd.GS
import RegProd.Corr

/-! Pinned statements (proofs deferred). -/

namespace RegProd

open Finset

/-- Lemma 3 (label gs). -/
theorem gs_regular {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (hk : Fintype.card G = k ^ 2) (F : G → Fin 4 → ℤ)
    (hF : IsSign F) (hc : IsComplementary F) (hs : ∀ i, ∑ x : G, F x i = (k : ℤ)) :
    ∃ H : Matrix (Fin 4 × G) (Fin 4 × G) ℤ, IsRegularHadamard H (2 * (k : ℤ)) := by
  exact ⟨GSmat F, gs_main k hk F hF hc hs⟩

/-- Proposition 4, sign and sum part. -/
theorem prodF_sign_and_sum {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t : ℕ) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hA : IsSign A) (r : ℤ) (hs : ∀ i, ∑ u : G, A u i = r) :
    IsSign (prodF U A) ∧ ∀ i, ∑ xu : V × G, prodF U A xu i = (t : ℤ) * r := by
  obtain ⟨hsc, hVc, hsum, hcorr⟩ := hU
  exact ⟨prodF_sign hsc hA, fun i => prodF_sum hsum r hs i⟩

/-- Proposition 4, sufficiency. -/
theorem prodF_complementary_of_right {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t r : ℕ) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hA : IsSign A) (hcard : Fintype.card G = r ^ 2)
    (hc : IsComplementary A) (hs : ∀ i, ∑ u : G, A u i = (r : ℤ))
    (hR : RightCondition A) :
    IsComplementary (prodF U A) := by
  exact prod_compl t r U hU A hcard hc hR

/-- Proposition 4, necessity (`t` odd, `t > 1`). -/
theorem right_of_prodF_complementary {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t r : ℕ) (ht : Odd t) (ht1 : 1 < t) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hA : IsSign A) (hcard : Fintype.card G = r ^ 2)
    (hc : IsComplementary A) (hs : ∀ i, ∑ u : G, A u i = (r : ℤ))
    (hP : IsComplementary (prodF U A)) :
    RightCondition A := by
  exact right_of_compl t r ht ht1 U hU A hP

end RegProd
