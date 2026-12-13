import RegProd.Ray

/-! The line sums `T`, `S`, and the matrix `K`. `T a b = η(det(z^a, z^b))`,
`S i j = ∑_{l<m} (-1)^l T(i, j + 4 l)`, and `Kmat z a b = S a b`. -/

noncomputable section

namespace RegProd

open Finset

section Lines

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def Tfun (z : F × F) (a b : ℕ) : ℤ := Plane.eta (Plane.det (Plane.gpow z a) (Plane.gpow z b))

def Sfun (z : F × F) (i j : ℕ) : ℤ :=
  ∑ l ∈ range ((Fintype.card F + 1) / 4), (-1 : ℤ) ^ l * Tfun z i (j + 4 * l)

theorem det_antisymm (x y : F × F) : Plane.det y x = - Plane.det x y := by
  unfold Plane.det
  ring

theorem det_gmul_right (x y u : F × F) :
    Plane.det (Plane.gmul x u) (Plane.gmul y u) = (u.1 ^ 2 + u.2 ^ 2) * Plane.det x y := by
  simp only [Plane.det, Plane.gmul]
  ring

variable {z : F × F}

theorem T_antisymm (hq : Fintype.card F % 4 = 3) (a b : ℕ) :
    Tfun z b a = - Tfun z a b := by
  unfold Tfun
  rw [det_antisymm, eta_neg hq]

theorem T_succ (hq : Fintype.card F % 4 = 3) (hz : Plane.IsGen z) (a b : ℕ) :
    Tfun z (a + 1) (b + 1) = - Tfun z a b := by
  unfold Tfun
  show Plane.eta (Plane.det (Plane.gmul (Plane.gpow z a) z) (Plane.gmul (Plane.gpow z b) z)) = _
  rw [det_gmul_right, eta_mul, eta_norm hq hz]
  ring

theorem T_shift (hq : Fintype.card F % 4 = 3) (hz : Plane.IsGen z) (a b s : ℕ) :
    Tfun z (a + s) (b + s) = (-1) ^ s * Tfun z a b := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, ← add_assoc, T_succ hq hz, ih, pow_succ]
    ring

theorem T_period (hq : Fintype.card F % 4 = 3) (hz : Plane.IsGen z) (a b : ℕ) :
    Tfun z a (b + (Fintype.card F + 1)) = - Tfun z a b := by
  unfold Tfun
  rw [add_comm b (Fintype.card F + 1),
    Plane.gpow_add_scalar_period (Plane.gpow_norm_plane hq z) b,
    Plane.fourier_det_smul_right, eta_mul, eta_norm hq hz]
  ring

theorem S_shift_right (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (i j : ℕ) :
    Sfun z i (j + 4) = - Sfun z i j := by
  have hm : Odd ((Fintype.card F + 1) / 4) := by rw [Nat.odd_iff]; omega
  have h4 : 4 * ((Fintype.card F + 1) / 4) = Fintype.card F + 1 := by omega
  have hq4 : Fintype.card F % 4 = 3 := by omega
  unfold Sfun
  exact alt_shift hm (g := Tfun z i)
    (fun n => by rw [h4]; exact T_period hq4 hz i n) j

theorem S_diag (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (i j : ℕ) :
    Sfun z (i + 4) (j + 4) = Sfun z i j := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  unfold Sfun
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [show j + 4 + 4 * l = (j + 4 * l) + 4 by ring, T_shift hq4 hz _ _ 4]
  norm_num

theorem S_down (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (i j : ℕ) :
    Sfun z (i + 4) j = - Sfun z i j := by
  have h1 := S_shift_right hq hz (i + 4) j
  rw [S_diag hq hz i j] at h1
  linarith

theorem S_reduce_aux (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (j : ℕ) :
    ∀ (t i : ℕ), Sfun z (i + 4 * t) j = (-1) ^ t * Sfun z i j := by
  intro t
  induction t with
  | zero => intro i; simp
  | succ t ih =>
    intro i
    rw [show i + 4 * (t + 1) = (i + 4 * t) + 4 by ring, S_down hq hz, ih, pow_succ]
    ring

theorem S_reduce (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (i j : ℕ) :
    Sfun z i j = (-1) ^ (i / 4) * Sfun z (i % 4) j := by
  have h := S_reduce_aux hq hz j (i / 4) (i % 4)
  rw [show i % 4 + 4 * (i / 4) = i by omega] at h
  exact h

theorem S_eq_W (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) {i j : ℕ} (hij : i ≤ j) :
    Sfun z i j = (-1) ^ i * Wfun z (j - i) := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  unfold Sfun Wfun
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  have e := T_shift hq4 hz 0 (j - i + 4 * l) i
  rw [show 0 + i = i by omega, show j - i + 4 * l + i = j + 4 * l by omega] at e
  have e0 : Tfun z 0 (j - i + 4 * l) =
      Plane.eta (Plane.det ((1 : F), (0 : F)) (Plane.gpow z (j - i + 4 * l))) := rfl
  rw [e, e0]
  ring

theorem Kmat_eq_S (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (a b : Fin 4) :
    Kmat z a b = Sfun z a b := by
  show (-1 : ℤ) ^ (a : ℕ) * (if (a : ℕ) ≤ (b : ℕ) then Wfun z ((b : ℕ) - (a : ℕ))
    else -Wfun z ((b : ℕ) + 4 - (a : ℕ))) = _
  by_cases h : (a : ℕ) ≤ (b : ℕ)
  · rw [if_pos h, S_eq_W hq hz h]
  · rw [if_neg h]
    have hb : (a : ℕ) ≤ (b : ℕ) + 4 := by have := a.isLt; omega
    have h1 := S_shift_right hq hz (a : ℕ) (b : ℕ)
    have h2 := S_eq_W hq hz hb
    rw [h2] at h1
    linarith

theorem S_reduce' (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (i : ℕ) (j : Fin 4) :
    Sfun z i j = (-1) ^ (i / 4) * Kmat z (jidx i) j := by
  have h := S_reduce hq hz i j
  have h2 := Kmat_eq_S hq hz (jidx i) j
  rw [h]
  exact congrArg (fun x => (-1 : ℤ) ^ (i / 4) * x) h2.symm

theorem Wfun_eq_S (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (n : ℕ) :
    Wfun z n = Sfun z 0 n := by
  have h := S_eq_W hq hz (Nat.zero_le n)
  simpa using h.symm

theorem Wfun_add_four (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (n : ℕ) :
    Wfun z (n + 4) = - Wfun z n := by
  rw [Wfun_eq_S hq hz, Wfun_eq_S hq hz]
  exact S_shift_right hq hz 0 n

end Lines

end RegProd
