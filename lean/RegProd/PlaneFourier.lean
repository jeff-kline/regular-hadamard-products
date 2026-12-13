import RegProd.Defs
import RegProd.Build
import RegProd.Ray
import RegProd.Plane.Fourier

/-! Generic Fourier analysis on the plane `F × F` with the determinant pairing. -/

noncomputable section

namespace RegProd

open Finset

section PlaneFourier

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem sum_det_left {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (u : F × F) :
    ∑ d, ψ (Plane.det u d) = if u = 0 then (Fintype.card F : ℂ) ^ 2 else 0 := by
  have h := Plane.determinant_character_sum ψ hψ (-u)
  have e : ∀ d : F × F, Plane.det u d = Plane.det d (-u) := by
    intro d
    unfold Plane.det
    simp only [Prod.fst_neg, Prod.snd_neg]
    ring
  simp_rw [e]
  rw [h]
  simp

theorem fourier_inj {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (c : F × F → ℂ)
    (h : ∀ d, ∑ s, c s * ψ (Plane.det s d) = 0) : ∀ s, c s = 0 := by
  intro s0
  have hq : (Fintype.card F : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have step : ∀ s : F × F, ∑ d, c s * ψ (Plane.det s d) * ψ (-(Plane.det s0 d)) =
      if s = s0 then c s * (Fintype.card F : ℂ) ^ 2 else 0 := by
    intro s
    have e' : ∀ d : F × F, Plane.det s d + -(Plane.det s0 d) = Plane.det (s - s0) d := by
      intro d
      unfold Plane.det
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have e : ∀ d : F × F, c s * ψ (Plane.det s d) * ψ (-(Plane.det s0 d)) =
        c s * ψ (Plane.det (s - s0) d) := by
      intro d
      rw [mul_assoc, ← AddChar.map_add_eq_mul, e' d]
    rw [Finset.sum_congr rfl (fun d _ => e d), ← Finset.mul_sum, sum_det_left hψ]
    by_cases hs : s = s0
    · have h1 : s - s0 = 0 := sub_eq_zero.mpr hs
      rw [if_pos h1, if_pos hs]
    · have h1 : ¬ (s - s0 = 0) := fun h => hs (sub_eq_zero.mp h)
      rw [if_neg h1, if_neg hs, mul_zero]
  have h0 : ∑ d, (∑ s, c s * ψ (Plane.det s d)) * ψ (-(Plane.det s0 d)) = 0 :=
    Finset.sum_eq_zero (fun d _ => by rw [h d, zero_mul])
  have h1 : ∑ d, (∑ s, c s * ψ (Plane.det s d)) * ψ (-(Plane.det s0 d)) =
      c s0 * (Fintype.card F : ℂ) ^ 2 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun s _ => step s)]
    simp
  exact (mul_eq_zero.mp (h1.symm.trans h0)).resolve_right hq

theorem cross_identity (ψ : AddChar F ℂ) (g h : F × F → ℤ) (d : F × F) :
    (starRingEnd ℂ) (∑ y, (g y : ℂ) * ψ (Plane.det y d)) *
        (∑ y, (h y : ℂ) * ψ (Plane.det y d)) =
      ∑ s, ((∑ y, g y * h (y + s) : ℤ) : ℂ) * ψ (Plane.det s d) := by
  have hconj : ∀ y : F × F, (starRingEnd ℂ) ((g y : ℂ) * ψ (Plane.det y d)) =
      (g y : ℂ) * ψ (-(Plane.det y d)) := by
    intro y
    rw [map_mul, map_intCast, ← AddChar.map_neg_eq_conj]
  have hL : (starRingEnd ℂ) (∑ y, (g y : ℂ) * ψ (Plane.det y d)) *
        (∑ y, (h y : ℂ) * ψ (Plane.det y d)) =
      ∑ y, ∑ y', (g y : ℂ) * ψ (-(Plane.det y d)) * ((h y' : ℂ) * ψ (Plane.det y' d)) := by
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [hconj y, Finset.mul_sum]
  have hR : ∑ s, ((∑ y, g y * h (y + s) : ℤ) : ℂ) * ψ (Plane.det s d) =
      ∑ y, ∑ s, (g y : ℂ) * (h (y + s) : ℂ) * ψ (Plane.det s d) := by
    have h1 : ∀ s : F × F, ((∑ y, g y * h (y + s) : ℤ) : ℂ) * ψ (Plane.det s d) =
        ∑ y, (g y : ℂ) * (h (y + s) : ℂ) * ψ (Plane.det s d) := by
      intro s
      push_cast
      rw [Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun s _ => h1 s)]
    exact Finset.sum_comm
  rw [hL, hR]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine (Equiv.sum_comp (Equiv.addLeft y)
    (fun y' => (g y : ℂ) * ψ (-(Plane.det y d)) * ((h y' : ℂ) * ψ (Plane.det y' d)))).symm.trans
    (Finset.sum_congr rfl (fun s _ => ?_))
  show (g y : ℂ) * ψ (-(Plane.det y d)) * ((h (y + s) : ℂ) * ψ (Plane.det (y + s) d)) =
    (g y : ℂ) * (h (y + s) : ℂ) * ψ (Plane.det s d)
  have e : ψ (-(Plane.det y d)) * ψ (Plane.det (y + s) d) = ψ (Plane.det s d) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    unfold Plane.det
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  calc (g y : ℂ) * ψ (-(Plane.det y d)) * ((h (y + s) : ℂ) * ψ (Plane.det (y + s) d))
      = (g y : ℂ) * (h (y + s) : ℂ) * (ψ (-(Plane.det y d)) * ψ (Plane.det (y + s) d)) := by ring
    _ = _ := by rw [e]

/-- A flat spectrum gives a delta correlation. -/
theorem corr_of_flat {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (f : F × F → Fin 4 → ℤ) (N : ℤ)
    (hflat : ∀ d, ∑ k : Fin 4, (starRingEnd ℂ) (fhat ψ f k d) * fhat ψ f k d = (N : ℂ))
    (s : F × F) :
    ∑ x, ∑ k : Fin 4, f x k * f (x + s) k = if s = 0 then N else 0 := by
  have hC' : ∀ s : F × F, ((∑ x, ∑ k : Fin 4, f x k * f (x + s) k : ℤ) : ℂ) =
      ∑ k : Fin 4, ((∑ y, f y k * f (y + s) k : ℤ) : ℂ) := by
    intro s
    push_cast
    exact Finset.sum_comm
  have hcross : ∀ d, ∑ k : Fin 4, (starRingEnd ℂ) (fhat ψ f k d) * fhat ψ f k d =
      ∑ s, ((∑ x, ∑ k : Fin 4, f x k * f (x + s) k : ℤ) : ℂ) * ψ (Plane.det s d) := by
    intro d
    have h1 : ∀ k : Fin 4, (starRingEnd ℂ) (fhat ψ f k d) * fhat ψ f k d =
        ∑ s, ((∑ y, f y k * f (y + s) k : ℤ) : ℂ) * ψ (Plane.det s d) :=
      fun k => cross_identity ψ (fun y => f y k) (fun y => f y k) d
    rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [← Finset.sum_mul, hC' s]
  have hdelta : ∀ d, ∑ s : F × F, (if s = 0 then (N : ℂ) else 0) * ψ (Plane.det s d) = (N : ℂ) := by
    intro d
    simp [ite_mul, Plane.det]
  have hc := fourier_inj hψ
    (fun s => ((∑ x, ∑ k : Fin 4, f x k * f (x + s) k : ℤ) : ℂ) -
      (if s = 0 then (N : ℂ) else 0)) (by
      intro d
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hcross d, hdelta d, hflat d, sub_self]) s
  try simp only at hc
  by_cases hs : s = 0
  · rw [if_pos hs] at hc ⊢
    exact_mod_cast sub_eq_zero.mp hc
  · rw [if_neg hs, sub_zero] at hc
    rw [if_neg hs]
    exact_mod_cast hc

def Dfun (f : F × F → Fin 4 → ℤ) (s : F × F) : ℤ :=
  ∑ x, (f x 0 * f (x + s) 2 - f x 1 * f (x + s) 3)

/-- Real-valued `conj(Â₀) Â₂ - conj(Â₁) Â₃` gives the right condition. -/
theorem right_of_im {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) (f : F × F → Fin 4 → ℤ)
    (hIm : ∀ d, ((starRingEnd ℂ) (fhat ψ f 0 d) * fhat ψ f 2 d -
      (starRingEnd ℂ) (fhat ψ f 1 d) * fhat ψ f 3 d).im = 0) :
    RightCondition f := by
  intro s
  have hZ : ∀ d, (starRingEnd ℂ) (fhat ψ f 0 d) * fhat ψ f 2 d -
      (starRingEnd ℂ) (fhat ψ f 1 d) * fhat ψ f 3 d =
        ∑ s, (Dfun f s : ℂ) * ψ (Plane.det s d) := by
    intro d
    have e0 : (starRingEnd ℂ) (fhat ψ f 0 d) * fhat ψ f 2 d =
        ∑ s, ((∑ y, f y 0 * f (y + s) 2 : ℤ) : ℂ) * ψ (Plane.det s d) :=
      cross_identity ψ (fun y => f y 0) (fun y => f y 2) d
    have e1 : (starRingEnd ℂ) (fhat ψ f 1 d) * fhat ψ f 3 d =
        ∑ s, ((∑ y, f y 1 * f (y + s) 3 : ℤ) : ℂ) * ψ (Plane.det s d) :=
      cross_identity ψ (fun y => f y 1) (fun y => f y 3) d
    rw [e0, e1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hD : (Dfun f s : ℂ) = ((∑ y, f y 0 * f (y + s) 2 : ℤ) : ℂ) -
        ((∑ y, f y 1 * f (y + s) 3 : ℤ) : ℂ) := by
      simp only [Dfun]
      push_cast
      rw [Finset.sum_sub_distrib]
    rw [hD]
    ring
  have hsym : ∀ d, ∑ s, ((Dfun f s : ℂ) - (Dfun f (-s) : ℂ)) * ψ (Plane.det s d) = 0 := by
    intro d
    have h1 : (starRingEnd ℂ) (∑ s, (Dfun f s : ℂ) * ψ (Plane.det s d)) =
        ∑ s, (Dfun f s : ℂ) * ψ (Plane.det s d) := by
      rw [← hZ d]
      exact Complex.conj_eq_iff_im.mpr (hIm d)
    rw [map_sum] at h1
    have h2 : ∑ s : F × F, (starRingEnd ℂ) ((Dfun f s : ℂ) * ψ (Plane.det s d)) =
        ∑ s : F × F, (Dfun f (-s) : ℂ) * ψ (Plane.det s d) := by
      have h3 : ∀ s : F × F, (starRingEnd ℂ) ((Dfun f s : ℂ) * ψ (Plane.det s d)) =
          (fun t : F × F => (Dfun f (-t) : ℂ) * ψ (Plane.det t d)) (-s) := by
        intro s
        show _ = (Dfun f (- -s) : ℂ) * ψ (Plane.det (-s) d)
        rw [neg_neg, map_mul, map_intCast, ← AddChar.map_neg_eq_conj]
        congr 2
        unfold Plane.det
        simp only [Prod.fst_neg, Prod.snd_neg]
        ring
      rw [Finset.sum_congr rfl (fun s _ => h3 s)]
      exact Equiv.sum_comp (Equiv.neg (F × F))
        (fun t : F × F => (Dfun f (-t) : ℂ) * ψ (Plane.det t d))
    rw [h2] at h1
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← h1, sub_self]
  have hc := fourier_inj hψ (fun s => (Dfun f s : ℂ) - (Dfun f (-s) : ℂ)) hsym s
  try simp only at hc
  have hD : Dfun f s = Dfun f (-s) := by exact_mod_cast sub_eq_zero.mp hc
  show Dfun f s = ∑ x, (f x 0 * f (x - s) 2 - f x 1 * f (x - s) 3)
  rw [hD]
  simp only [Dfun, sub_eq_add_neg]

/-- The Gauss sum is purely imaginary. -/
theorem conj_gauss (hq4 : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    (starRingEnd ℂ) (Plane.fourierGauss ψ) = - Plane.fourierGauss ψ := by
  have h := Plane.fourierGauss_sq hq4 ψ hψ
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  simp [pow_two] at hre him
  have hx : (Plane.fourierGauss ψ).re = 0 := by
    by_contra hx
    have hy : (Plane.fourierGauss ψ).im = 0 := by
      have : (Plane.fourierGauss ψ).re * (Plane.fourierGauss ψ).im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hx
    rw [hy] at hre
    nlinarith [mul_self_nonneg (Plane.fourierGauss ψ).re]
  apply Complex.ext <;> simp [hx]

end PlaneFourier

end RegProd
