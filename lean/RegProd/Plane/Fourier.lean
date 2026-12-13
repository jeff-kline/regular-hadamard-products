import RegProd.Plane.Basic

/-!
Fourier analysis on the plane.

Copied from the prime-power-squares formalization:
J. Kline, Hadamard matrices of order 2^s q^2 (prime-power squares), v0.2.0,
doi:10.5281/zenodo.25078834, file PPSq/FourierCharacter.lean, file PPSq/FourierRays.lean (up to fourier_ray_det), file PPSq/FourierInversion.lean (determinant_character_sum only).
License of the source: GPL-3.0-only. Namespace renamed PPSq -> RegProd.Plane; imports adjusted;
parts about Q(zeta), quaternions, Hmat, sigma are omitted. Proofs are unchanged.
-/

noncomputable section

namespace RegProd.Plane

section FC


open Finset AddChar

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private abbrev complexEta (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

/-- The complex quadratic Gauss sum used in the coordinate Fourier formula. -/
def fourierGauss (ψ : AddChar F ℂ) : ℂ := gaussSum (complexEta F) ψ

theorem fourier_exists_primitive (F : Type*) [Field F] [Fintype F] :
    ∃ ψ : AddChar F ℂ, ψ.IsPrimitive :=
  ⟨FiniteField.primitiveChar_to_Complex F, FiniteField.primitiveChar_to_Complex_isPrimitive F⟩

private theorem fourier_eta_neg_one (hq : Fintype.card F % 4 = 3) :
    eta (-1 : F) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => FiniteField.isSquare_neg_one_iff.mp h hq)

private theorem complexEta_ne_one (hq : Fintype.card F % 4 = 3) : complexEta F ≠ 1 := by
  intro h
  have H := DFunLike.congr_fun h (-1 : F)
  rw [MulChar.one_apply isUnit_neg_one] at H
  change (eta (-1 : F) : ℂ) = 1 at H
  rw [fourier_eta_neg_one hq] at H
  norm_num at H

theorem fourierGauss_sq (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) : fourierGauss ψ ^ 2 = -(Fintype.card F : ℂ) := by
  rw [fourierGauss, gaussSum_sq (complexEta_ne_one hq)
    ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)) hψ]
  change (eta (-1 : F) : ℂ) * (Fintype.card F : ℂ) = _
  rw [fourier_eta_neg_one hq] <;> norm_num

private theorem sum_zero_units (f : F → ℂ) :
    (∑ t : F, f t) = f 0 + ∑ u : Fˣ, f u := by
  classical
  rw [Fintype.sum_eq_add_sum_subtype_ne f 0]
  exact congrArg (f 0 + ·) (unitsEquivNeZero.sum_comp (fun x : {a : F // a ≠ 0} => f x.1)).symm

private theorem fourier_even_units (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (d : F) :
    (∑ u : Fˣ, ψ ((u : F) * d)) = (if d = 0 then (Fintype.card F : ℂ) else 0) - 1 := by
  have h := AddChar.sum_mulShift d hψ
  rw [sum_zero_units (fun x : F => ψ (x * d))] at h
  simp only [zero_mul, AddChar.map_zero_eq_one, Nat.cast_ite, Nat.cast_zero] at h
  linear_combination h

private theorem fourier_odd_units (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ) (d : F) :
    (∑ u : Fˣ, (eta (u : F) : ℂ) * ψ ((u : F) * d)) = (eta d : ℂ) * fourierGauss ψ := by
  have hz : eta (0 : F) = 0 := quadraticChar_zero
  calc
    _ = gaussSum (complexEta F) (ψ.mulShift d) := by
      change _ = ∑ x : F, (eta x : ℂ) * ψ (d * x)
      rw [sum_zero_units (fun x : F => (eta x : ℂ) * ψ (d * x))]
      simp only [hz, Int.cast_zero, zero_mul, zero_add, mul_comm d]
    _ = _ := by
      by_cases hd : d = 0
      · subst d
        rw [AddChar.mulShift_zero, gaussSum_one_right (complexEta_ne_one hq), hz, Int.cast_zero, zero_mul]
      · let u := Units.mk0 d hd
        change gaussSum (complexEta F) (ψ.mulShift (u : F)) = _
        rw [gaussSum_mulShift_eq, ((quadraticChar_isQuadratic F).comp (Int.castRingHom ℂ)).inv] <;> rfl

/-- A line contributes its constant coefficient and its quadratic-character coefficient. -/
theorem fourier_unit_sum (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (d : F) (A B : ℂ) :
    (∑ u : Fˣ, ψ ((u : F) * d) * (A + (eta (u : F) : ℂ) * B)) =
      ((if d = 0 then (Fintype.card F : ℂ) else 0) - 1) * A +
        fourierGauss ψ * (eta d : ℂ) * B := by
  calc
    _ = ∑ u : Fˣ, (ψ ((u : F) * d) * A + ((eta (u : F) : ℂ) * ψ ((u : F) * d)) * B) := by
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        fourier_even_units ψ hψ, fourier_odd_units hq]
      ring

variable {I : Type*} [Fintype I]

/-- The even part sums to its full-field multiple at frequency zero. -/
theorem fourier_lines_zero (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (A B : I → ℂ) :
    (∑ i, A i) + (∑ i, ∑ u : Fˣ, ψ ((u : F) * 0) * (A i + (eta (u : F) : ℂ) * B i)) =
      (Fintype.card F : ℂ) * ∑ i, A i := by
  have hz : eta (0 : F) = 0 := quadraticChar_zero
  simp_rw [fourier_unit_sum hq ψ hψ]
  simp only [ite_true, hz, Int.cast_zero, mul_zero, zero_mul, add_zero, ← Finset.mul_sum]
  ring

/-- At nonzero frequency the even part singles out its kernel line and the odd part
is the determinant-character transform times the Gauss sum. -/
theorem fourier_lines_nonzero (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ)
    (hψ : ψ.IsPrimitive) (d : I → F) (A B : I → ℂ) (j : I) (hd : ∀ i, d i = 0 ↔ i = j) :
    (∑ i, A i) + (∑ i, ∑ u : Fˣ, ψ ((u : F) * d i) * (A i + (eta (u : F) : ℂ) * B i)) =
      (Fintype.card F : ℂ) * A j + fourierGauss ψ * ∑ i, (eta (d i) : ℂ) * B i := by
  classical
  simp_rw [fourier_unit_sum hq ψ hψ, hd, sub_mul, one_mul, mul_assoc (fourierGauss ψ)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [ite_mul] <;> ring


end FC

section FR


variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {z : F × F}

theorem fourier_ray_cases (hq : Fintype.card F % 4 = 3) (hz : IsGen z) (y : F × F)
    (hy : y ≠ 0) :
    ∃ i : Fin (Fintype.card F + 1), ∃ u : Fˣ, y = (u : F) • gpow z i := by
  obtain ⟨i, a, ha, he⟩ := (gpow_lines_plane hq hz y hy).exists
  exact ⟨i, Units.mk0 a ha, he⟩

private def fourierRayPoint (z : F × F) : Option (Fin (Fintype.card F + 1) × Fˣ) → F × F
  | none => 0
  | some (i, u) => (u : F) • gpow z i

private theorem fourierRayPoint_bijective (hq : Fintype.card F % 4 = 3) (hz : IsGen z) :
    Function.Bijective (fourierRayPoint z) := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨?_, ?_⟩
  · intro y
    by_cases hy : y = 0
    · exact ⟨none, hy.symm⟩
    obtain ⟨i, u, hi⟩ := fourier_ray_cases hq hz y hy
    exact ⟨some (i, u), hi.symm⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.card_eq_card_units_add_one F]
    ring

theorem fourier_ray_ne_zero (hq : Fintype.card F % 4 = 3) (hz : IsGen z)
    (i : Fin (Fintype.card F + 1)) (u : Fˣ) : (u : F) • gpow z i ≠ 0 := by
  intro he
  have h : some (i, u) = none := (fourierRayPoint_bijective hq hz).injective he
  cases h

theorem fourier_ray_sum (hq : Fintype.card F % 4 = 3) (hz : IsGen z)
    {M : Type*} [AddCommMonoid M] (f : F × F → M) :
    ∑ x, f x = f 0 + ∑ i : Fin (Fintype.card F + 1), ∑ u : Fˣ, f ((u : F) • gpow z i) := by
  classical
  rw [← (fourierRayPoint_bijective hq hz).sum_comp f, Fintype.sum_option, Fintype.sum_prod_type] <;> rfl

theorem fourier_det_smul_left (a b : F × F) (c : F) :
    det (c • a) b = c * det a b := by
  change c * a.1 * b.2 - c * a.2 * b.1 = c * (a.1 * b.2 - a.2 * b.1)
  ring

theorem fourier_det_smul_right (a b : F × F) (c : F) :
    det a (c • b) = c * det a b := by
  change a.1 * (c * b.2) - a.2 * (c * b.1) = c * (a.1 * b.2 - a.2 * b.1)
  ring

private theorem ray_proportional {a b : F × F} (hb : b ≠ 0) (hd : det a b = 0) :
    ∃ c : F, a = c • b := by
  have h : a.1 * b.2 = a.2 * b.1 := sub_eq_zero.mp hd
  by_cases hb₁ : b.1 = 0
  · have hb₂ : b.2 ≠ 0 := fun h₂ => hb (Prod.ext hb₁ h₂)
    refine ⟨a.2 / b.2, Prod.ext ?_ ?_⟩
    · change a.1 = a.2 / b.2 * b.1
      rw [div_mul_eq_mul_div₀, eq_div_iff hb₂]
      exact h
    · exact (div_mul_cancel₀ _ hb₂).symm
  · refine ⟨a.1 / b.1, Prod.ext ?_ ?_⟩
    · exact (div_mul_cancel₀ _ hb₁).symm
    · change a.2 = a.1 / b.1 * b.2
      rw [div_mul_eq_mul_div₀, eq_div_iff hb₁]
      exact h.symm

theorem fourier_ray_det (hq : Fintype.card F % 4 = 3) (hz : IsGen z)
    (i : Fin (Fintype.card F + 1)) (u : Fˣ) (r : Fin (Fintype.card F + 1)) :
    det ((u : F) • gpow z i) (gpow z r) = 0 ↔ r = i := by
  constructor
  · intro he
    have hr : gpow z r ≠ 0 := by simpa using fourier_ray_ne_zero hq hz r 1
    obtain ⟨c, hc⟩ := ray_proportional hr he
    have hi := fourier_ray_ne_zero hq hz i u
    have hc0 : c ≠ 0 := fun h => hi (by simpa only [h, zero_smul] using hc)
    exact (gpow_lines_plane hq hz _ hi).unique (y₁ := r) (y₂ := i) ⟨c, hc0, hc⟩
      ⟨(u : F), u.ne_zero, rfl⟩
  · rintro rfl
    rw [fourier_det_smul_left]
    simp [det, mul_comm]

end FR

section FI
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Summing over all frequencies detects precisely the zero displacement. -/
theorem determinant_character_sum (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (d : F × F) :
    (∑ y, ψ (det y d)) = if d = 0 then (Fintype.card F : ℂ) ^ 2 else 0 := by
  rcases d with ⟨a, b⟩
  have hd (i j : F) : det (i,j) (a,b) = i * b + j * (-a) := by simp [det, sub_eq_add_neg]
  rw [Fintype.sum_prod_type]
  simp_rw [hd, AddChar.map_add_eq_mul, ← Finset.mul_sum]
  rw [← Finset.sum_mul, AddChar.sum_mulShift b hψ, AddChar.sum_mulShift (-a) hψ]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp [ha, hb, Prod.ext_iff, pow_two]

end FI

end RegProd.Plane
