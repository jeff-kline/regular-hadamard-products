import RegProd.KFacts

/-! The shape of `K`, moved out of `TierB` so later helper files can use it. -/

noncomputable section

namespace RegProd

section KShape

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem lemma5_K_proof (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z) :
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

end KShape

end RegProd
