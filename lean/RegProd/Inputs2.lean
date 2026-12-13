import RegProd.Inputs

/-! Proofs of `right_input` and `concentrated_input`. -/

noncomputable section

namespace RegProd

open Finset

section Inputs2

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem right_input_proof (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z) :
    IsSign (Afac z) ∧ IsComplementary (Afac z) ∧
    (∀ i, ∑ u, Afac z u i = (Fintype.card F : ℤ)) ∧ RightCondition (Afac z) := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  obtain ⟨hW0, hW3, hshape, hKK, hq2⟩ := lemma5_K_proof hq hz
  have h0 : ∑ k : Fin 4, (∑ j, tabB j k) ^ 2 = 4 := by
    simp only [tabB_colsum]
    simp [Fin.sum_univ_four]
  have hj : ∀ j : Fin 4, ∑ k : Fin 4,
      ((Fintype.card F : ℤ) * (tabB j k) ^ 2 + (tz z tabT j k) ^ 2) =
        4 * (Fintype.card F : ℤ) := by
    intro j
    simp only [tz, hshape]
    fin_cases j <;> simp [Fin.sum_univ_four, tabB, tabT] <;>
      first | linarith [hq2] | nlinarith [hq2]
  have hc : ∀ j : Fin 4, (tz z tabT j 0 * tabB j 2 - tabB j 0 * tz z tabT j 2) -
      (tz z tabT j 1 * tabB j 3 - tabB j 1 * tz z tabT j 3) = 0 := by
    intro j
    simp only [tz, hshape]
    fin_cases j <;> simp [Fin.sum_univ_four, tabB, tabT] <;>
      first | ring1 | linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x k
    by_cases hx : x = 0
    · subst hx
      show build z tabB tabT 0 k = 1 ∨ build z tabB tabT 0 k = -1
      rw [build_zero, tabB_colsum k]
      left; rfl
    · obtain ⟨i, u, hi⟩ := Plane.fourier_ray_cases hq4 hz x hx
      subst hi
      show build z tabB tabT _ k = 1 ∨ build z tabB tabT _ k = -1
      rw [build_ray hq4 hz]
      have hv := tabBT_sign _ (eta_pm u) (jidx i) k
      rcases neg_one_pow_eq_or ℤ ((i : ℕ) / 4) with h | h <;> rcases hv with hv | hv <;>
        simp [h, hv]
  · intro s
    have h := build_corr hq hz tabB tabT h0 hj s
    have hcard : (Fintype.card (F × F) : ℤ) = (Fintype.card F : ℤ) ^ 2 := by
      rw [Fintype.card_prod]
      push_cast
      ring
    rw [hcard]
    exact h
  · intro i
    have h := sum_build hq hz tabB tabT i
    rw [tabB_colsum i, mul_one] at h
    exact h
  · exact build_right hq hz tabB tabT hc

theorem concentrated_input_proof (hq : Fintype.card F % 8 = 3) {z : F × F}
    (hz : Plane.IsGen z) : IsConcentrated (Fintype.card F) (Ufac z) := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  obtain ⟨hW0, hW3, hshape, hKK, hq2⟩ := lemma5_K_proof hq hz
  have h0 : ∑ k : Fin 4, (∑ j, tabY j k) ^ 2 = 4 := by
    simp only [tabY_colsum]
    simp [Fin.sum_univ_four]
  have hj : ∀ j : Fin 4, ∑ k : Fin 4,
      ((Fintype.card F : ℤ) * (tabY j k) ^ 2 + (tz z tabX j k) ^ 2) =
        4 * (Fintype.card F : ℤ) := by
    intro j
    simp only [tz, hshape]
    fin_cases j <;> simp [Fin.sum_univ_four, tabY, tabX] <;>
      first | linarith [hq2] | nlinarith [hq2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 0
    · subst hx
      refine ⟨0, Or.inl ?_, fun j hj => ?_⟩
      · rw [Ufac_zero hq4 hz]
        simp
      · rw [Ufac_zero hq4 hz]
        simp [hj]
    · obtain ⟨i, u, hi⟩ := Plane.fourier_ray_cases hq4 hz x hx
      subst hi
      have hU : Ufac z ((u : F) • Plane.gpow z i) = fun k =>
          (-1 : ℤ) ^ ((i : ℕ) / 4) *
            (if Plane.eta (u : F) = 1 then tabP (jidx i) k else tabM (jidx i) k) := by
        funext k
        exact build2_ray hq4 hz tabP tabM i u k
      rw [hU]
      refine isSignedCoord_mul_sign _ (neg_one_pow_eq_or ℤ _) ?_
      by_cases he : Plane.eta (u : F) = 1
      · have : (fun k => if Plane.eta (u : F) = 1 then tabP (jidx i) k else tabM (jidx i) k) =
            tabP (jidx i) := by
          funext k; rw [if_pos he]
        simp only [this]
        exact tabP_coord _
      · have : (fun k => if Plane.eta (u : F) = 1 then tabP (jidx i) k else tabM (jidx i) k) =
            tabM (jidx i) := by
          funext k; rw [if_neg he]
        simp only [this]
        exact tabM_coord _
  · rw [Fintype.card_prod]
    ring
  · funext k
    have h1 : 2 * ∑ x, Ufac z x k = (Fintype.card F : ℤ) * ∑ j, tabY j k := by
      rw [Finset.mul_sum, Finset.sum_congr rfl (fun x _ => two_Ufac hq4 hz x k)]
      exact sum_build hq hz tabY tabX k
    rw [tabY_colsum k] at h1
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs at h1 ⊢ <;> linarith
  · intro y
    have h := build_corr hq hz tabY tabX h0 hj y
    have e : ∑ x, ∑ k : Fin 4, build z tabY tabX x k * build z tabY tabX (x + y) k =
        4 * ∑ x, ∑ i, Ufac z x i * Ufac z (x + y) i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [← two_Ufac hq4 hz x k, ← two_Ufac hq4 hz (x + y) k]
      ring
    rw [e] at h
    split_ifs at h ⊢ <;> linarith

end Inputs2

end RegProd
