import RegProd.KFacts

/-! Proofs of the two Fourier statements of Lemma 5. -/

noncomputable section

namespace RegProd

open Finset

section Fourier5

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem lemma5_fourier_zero_proof (hq : Fintype.card F % 8 = 3) {z : F × F}
    (hz : Plane.IsGen z) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (H Z : Fin 4 → Fin 4 → ℤ)
    (k : Fin 4) :
    fhat ψ (build z H Z) k 0 = (Fintype.card F : ℂ) * ((∑ j, H j k : ℤ) : ℂ) := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hn : Fintype.card F + 1 = 4 * ((Fintype.card F + 1) / 4) := by omega
  have hodd : Odd ((Fintype.card F + 1) / 4) := by rw [Nat.odd_iff]; omega
  have hdet : ∀ y : F × F, Plane.det y 0 = 0 := by
    intro y
    simp [Plane.det]
  have hterm : ∀ (i : Fin (Fintype.card F + 1)) (u : Fˣ),
      (build z H Z ((u : F) • Plane.gpow z i) k : ℂ) *
        ψ (Plane.det ((u : F) • Plane.gpow z i) 0) =
      ψ ((u : F) * 0) * ((-1 : ℂ) ^ ((i : ℕ) / 4) * (H (jidx i) k : ℂ) +
        (Plane.eta (u : F) : ℂ) * ((-1 : ℂ) ^ ((i : ℕ) / 4) * (Z (jidx i) k : ℂ))) := by
    intro i u
    rw [build_ray hq4 hz H Z i u k, hdet, mul_zero, AddChar.map_zero_eq_one]
    push_cast
    ring
  have hA : ∑ i : Fin (Fintype.card F + 1), (-1 : ℂ) ^ ((i : ℕ) / 4) * (H (jidx i) k : ℂ) =
      ((∑ j, H j k : ℤ) : ℂ) := by
    have h := BL_one (Fintype.card F + 1) _ hn hodd (fun j : Fin 4 => (H j k : ℂ))
    simpa using h
  have key := Plane.fourier_lines_zero hq4 ψ hψ
    (fun i : Fin (Fintype.card F + 1) => (-1 : ℂ) ^ ((i : ℕ) / 4) * (H (jidx i) k : ℂ))
    (fun i : Fin (Fintype.card F + 1) => (-1 : ℂ) ^ ((i : ℕ) / 4) * (Z (jidx i) k : ℂ))
  unfold fhat
  rw [Plane.fourier_ray_sum hq4 hz, build_zero, hdet (0 : F × F), AddChar.map_zero_eq_one,
    mul_one]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun u _ => hterm i u))]
  rw [← hA]
  exact key

theorem lemma5_fourier_proof (hq : Fintype.card F % 8 = 3) {z : F × F}
    (hz : Plane.IsGen z) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (H Z : Fin 4 → Fin 4 → ℤ)
    (k : Fin 4) (i0 : Fin (Fintype.card F + 1)) (c : Fˣ) :
    fhat ψ (build z H Z) k ((c : F) • Plane.gpow z i0) =
      (-1 : ℂ) ^ ((i0 : ℕ) / 4) *
        ((Fintype.card F : ℂ) * (H (jidx i0) k : ℂ) -
          (Plane.eta (c : F) : ℂ) * Plane.fourierGauss ψ *
            ((∑ i' : Fin 4, Kmat z (jidx i0) i' * Z i' k : ℤ) : ℂ)) := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hn : Fintype.card F + 1 = 4 * ((Fintype.card F + 1) / 4) := by omega
  have hodd : Odd ((Fintype.card F + 1) / 4) := by rw [Nat.odd_iff]; omega
  have hdet0 : Plane.det (0 : F × F) ((c : F) • Plane.gpow z i0) = 0 := by
    simp [Plane.det]
  have hdd : ∀ i : Fin (Fintype.card F + 1),
      (c : F) * Plane.det (Plane.gpow z i) (Plane.gpow z i0) = 0 ↔ i = i0 := by
    intro i
    have h1 := Plane.fourier_ray_det hq4 hz i (1 : Fˣ) i0
    simp only [Units.val_one, one_smul] at h1
    constructor
    · intro h
      have h2 : Plane.det (Plane.gpow z i) (Plane.gpow z i0) = 0 := by
        rcases mul_eq_zero.mp h with h3 | h3
        · exact absurd h3 c.ne_zero
        · exact h3
      exact (h1.mp h2).symm
    · rintro rfl
      have : Plane.det (Plane.gpow z i) (Plane.gpow z i) = 0 := by
        unfold Plane.det
        ring
      rw [this, mul_zero]
  have hterm : ∀ (i : Fin (Fintype.card F + 1)) (u : Fˣ),
      (build z H Z ((u : F) • Plane.gpow z i) k : ℂ) *
        ψ (Plane.det ((u : F) • Plane.gpow z i) ((c : F) • Plane.gpow z i0)) =
      ψ ((u : F) * ((c : F) * Plane.det (Plane.gpow z i) (Plane.gpow z i0))) *
        ((-1 : ℂ) ^ ((i : ℕ) / 4) * (H (jidx i) k : ℂ) +
          (Plane.eta (u : F) : ℂ) * ((-1 : ℂ) ^ ((i : ℕ) / 4) * (Z (jidx i) k : ℂ))) := by
    intro i u
    rw [build_ray hq4 hz H Z i u k, Plane.fourier_det_smul_left, Plane.fourier_det_smul_right]
    push_cast
    ring
  have hA : ∑ i : Fin (Fintype.card F + 1), (-1 : ℂ) ^ ((i : ℕ) / 4) * (H (jidx i) k : ℂ) =
      ((∑ j, H j k : ℤ) : ℂ) := by
    have h := BL_one (Fintype.card F + 1) _ hn hodd (fun j : Fin 4 => (H j k : ℂ))
    simpa using h
  have key := Plane.fourier_lines_nonzero hq4 ψ hψ
    (fun i : Fin (Fintype.card F + 1) =>
      (c : F) * Plane.det (Plane.gpow z i) (Plane.gpow z i0))
    (fun i : Fin (Fintype.card F + 1) => (-1 : ℂ) ^ ((i : ℕ) / 4) * (H (jidx i) k : ℂ))
    (fun i : Fin (Fintype.card F + 1) => (-1 : ℂ) ^ ((i : ℕ) / 4) * (Z (jidx i) k : ℂ))
    i0 hdd
  -- the sum of eta(d_i) B_i
  have e1 : ∀ i : Fin (Fintype.card F + 1),
      ((Plane.eta ((c : F) * Plane.det (Plane.gpow z i) (Plane.gpow z i0)) : ℤ) : ℂ) *
        ((-1 : ℂ) ^ ((i : ℕ) / 4) * (Z (jidx i) k : ℂ)) =
      (Plane.eta (c : F) : ℂ) * ((-1 : ℂ) ^ ((i : ℕ) / 4) * (Tfun z i i0 : ℂ) *
        (Z (jidx i) k : ℂ)) := by
    intro i
    rw [eta_mul]
    simp only [Tfun]
    push_cast
    ring
  have hS' : ∀ j : Fin 4, ∑ l ∈ range ((Fintype.card F + 1) / 4),
      (-1 : ℂ) ^ l * (Tfun z ((j : ℕ) + 4 * l) i0 : ℂ) = -(Sfun z i0 j : ℂ) := by
    intro j
    have h : ∑ l ∈ range ((Fintype.card F + 1) / 4),
        (-1 : ℤ) ^ l * Tfun z ((j : ℕ) + 4 * l) i0 = - Sfun z i0 j := by
      unfold Sfun
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [T_antisymm hq4 (i0 : ℕ) ((j : ℕ) + 4 * l)]
      ring
    have h' := congrArg (fun x : ℤ => (x : ℂ)) h
    push_cast at h'
    exact h'
  have hsum : ∑ i : Fin (Fintype.card F + 1),
      ((Plane.eta ((c : F) * Plane.det (Plane.gpow z i) (Plane.gpow z i0)) : ℤ) : ℂ) *
        ((-1 : ℂ) ^ ((i : ℕ) / 4) * (Z (jidx i) k : ℂ)) =
      -((-1 : ℂ) ^ ((i0 : ℕ) / 4) * (Plane.eta (c : F) : ℂ) *
        ∑ j : Fin 4, ((Kmat z (jidx i0) j : ℤ) : ℂ) * (Z j k : ℂ)) := by
    rw [Finset.sum_congr rfl (fun i _ => e1 i), ← Finset.mul_sum]
    have hB := BL1 (Fintype.card F + 1) ((Fintype.card F + 1) / 4) hn
      (fun b : ℕ => (Tfun z b i0 : ℂ)) (fun j : Fin 4 => (Z j k : ℂ))
    have hB' : ∑ i : Fin (Fintype.card F + 1), (-1 : ℂ) ^ ((i : ℕ) / 4) * (Tfun z i i0 : ℂ) *
        (Z (jidx i) k : ℂ) = ∑ j : Fin 4, (Z j k : ℂ) * (-(Sfun z i0 j : ℂ)) := by
      refine hB.trans (Finset.sum_congr rfl (fun j _ => ?_))
      rw [hS' j]
    rw [hB']
    have hK : ∀ j : Fin 4, (Sfun z i0 j : ℂ) =
        (-1 : ℂ) ^ ((i0 : ℕ) / 4) * ((Kmat z (jidx i0) j : ℤ) : ℂ) := by
      intro j
      have h := S_reduce' hq hz (i0 : ℕ) j
      rw [h]
      push_cast
      rfl
    simp only [hK]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  unfold fhat
  rw [Plane.fourier_ray_sum hq4 hz, build_zero, hdet0, AddChar.map_zero_eq_one, mul_one]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun u _ => hterm i u))]
  rw [← hA]
  rw [key, hsum]
  push_cast
  ring

end Fourier5

end RegProd
