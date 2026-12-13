import RegProd.Theorems

/-! Non-vacuity: explicit data at `t = r = 3` on `ZMod 3 × ZMod 3`. -/

namespace RegProd

open Finset

/-- Rows indexed by `x`, columns by `y`, entry the length-4 vector. -/
def U3tab : Fin 3 → Fin 3 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]],
    ![![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]],
    ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, -1]]]

def A3tab : Fin 3 → Fin 3 → Fin 4 → ℤ :=
  ![![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, -1, -1]],
    ![![1, 1, 1, -1], ![1, 1, 1, 1], ![-1, -1, -1, 1]],
    ![![1, 1, 1, 1], ![-1, -1, 1, 1], ![-1, 1, 1, 1]]]

def U3 : ZMod 3 × ZMod 3 → Fin 4 → ℤ := fun p => U3tab p.1 p.2
def A3 : ZMod 3 × ZMod 3 → Fin 4 → ℤ := fun p => A3tab p.1 p.2

theorem U3_concentrated : IsConcentrated 3 U3 := by
  unfold IsConcentrated IsSignedCoord
  decide +kernel

theorem A3_sign : IsSign A3 := by
  unfold IsSign
  decide +kernel

theorem A3_complementary : IsComplementary A3 := by
  unfold IsComplementary
  decide +kernel

theorem A3_sums : ∀ i, ∑ u : ZMod 3 × ZMod 3, A3 u i = (3 : ℤ) := by
  decide +kernel

theorem A3_right : RightCondition A3 := by
  unfold RightCondition
  decide +kernel

theorem instance3_regular :
    ∃ H : Matrix (Fin 4 × ((ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3)))
        (Fin 4 × ((ZMod 3 × ZMod 3) × (ZMod 3 × ZMod 3))) ℤ,
      IsRegularHadamard H (2 * 3 * 3) := by
  have hcard : Fintype.card (ZMod 3 × ZMod 3) = 3 ^ 2 := by decide +kernel
  have hs : ∀ i, ∑ u : ZMod 3 × ZMod 3, A3 u i = ((3 : ℕ) : ℤ) := by
    intro i
    have h := A3_sums i
    exact_mod_cast h
  have h := regular_of_product 3 3 U3 U3_concentrated A3 A3_sign hcard A3_complementary hs A3_right
  simpa using h

end RegProd
