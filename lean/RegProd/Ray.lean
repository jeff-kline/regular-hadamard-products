import RegProd.Build
import RegProd.Plane.Basic
import RegProd.Plane.Fourier
import RegProd.Plane.LineSquare
import RegProd.Blocks

/-! Values of `build` on the nonzero rays, and quadratic-character facts. -/

noncomputable section

namespace RegProd

open Finset

section Ray

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem eta_neg_one (hq : Fintype.card F % 4 = 3) : Plane.eta (-1 : F) = -1 :=
  quadraticChar_neg_one_iff_not_isSquare.mpr (fun h => FiniteField.isSquare_neg_one_iff.mp h hq)

theorem eta_zero : Plane.eta (0 : F) = 0 := quadraticChar_zero

theorem eta_mul (x y : F) : Plane.eta (x * y) = Plane.eta x * Plane.eta y :=
  (quadraticChar F).map_mul x y

theorem eta_pow (x : F) (n : ℕ) : Plane.eta (x ^ n) = Plane.eta x ^ n :=
  map_pow (quadraticChar F) x n

theorem eta_neg (hq : Fintype.card F % 4 = 3) (x : F) : Plane.eta (-x) = - Plane.eta x := by
  have h : -x = (-1) * x := by ring
  rw [h, eta_mul, eta_neg_one hq]
  ring

theorem eta_norm (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : Plane.IsGen z) :
    Plane.eta (z.1 ^ 2 + z.2 ^ 2) = -1 := by
  obtain ⟨c, hc, _, hpow⟩ := Plane.gpow_card_add_one_plane hq hz
  have h1 := Plane.gpow_norm_plane hq z
  rw [h1] at hpow
  have h2 : z.1 ^ 2 + z.2 ^ 2 = c := congrArg Prod.fst hpow
  rw [h2]
  exact hc

theorem expo_spec {z x : F × F} (hz : Plane.IsGen z) (hx : x ≠ 0) :
    Plane.gpow z (Plane.expo z x) = x := by
  unfold Plane.expo
  rw [dif_pos (hz x hx)]
  first
    | exact Nat.find_spec (hz x hx)
    | (convert Nat.find_spec (hz x hx))

theorem ray_exp (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : Plane.IsGen z)
    (i : Fin (Fintype.card F + 1)) (u : Fˣ) (r : ℕ)
    (hr : Plane.gpow z r = (u : F) • Plane.gpow z i) :
    r % (Fintype.card F + 1) = (i : ℕ) ∧
      (-1 : ℤ) ^ (r / (Fintype.card F + 1)) = Plane.eta (u : F) := by
  have hnorm := Plane.gpow_norm_plane hq z
  have hN : z.1 ^ 2 + z.2 ^ 2 ≠ 0 := by
    intro h
    have h' := eta_norm hq hz
    rw [h, eta_zero] at h'
    norm_num at h'
  have hdec : Plane.gpow z r = (z.1 ^ 2 + z.2 ^ 2) ^ (r / (Fintype.card F + 1)) •
      Plane.gpow z (r % (Fintype.card F + 1)) := by
    have h' := Plane.gpow_blocks hnorm (r % (Fintype.card F + 1)) (r / (Fintype.card F + 1))
    rwa [Nat.div_add_mod] at h'
  have he : (u : F) • Plane.gpow z i = (z.1 ^ 2 + z.2 ^ 2) ^ (r / (Fintype.card F + 1)) •
      Plane.gpow z (r % (Fintype.card F + 1)) := hr.symm.trans hdec
  have hu := Plane.rayCoordinates_unique (Plane.rayPoint_injective hz hnorm) (i := i)
    (j := ⟨r % (Fintype.card F + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) u.ne_zero
    (pow_ne_zero _ hN) he
  refine ⟨?_, ?_⟩
  · exact (congrArg Fin.val hu.1).symm
  · rw [hu.2, eta_pow, eta_norm hq hz]

theorem build_ray (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : Plane.IsGen z)
    (H Z : Fin 4 → Fin 4 → ℤ) (i : Fin (Fintype.card F + 1)) (u : Fˣ) (k : Fin 4) :
    build z H Z ((u : F) • Plane.gpow z i) k =
      (-1) ^ ((i : ℕ) / 4) * (H (jidx i) k + Plane.eta (u : F) * Z (jidx i) k) := by
  have hx : (u : F) • Plane.gpow z i ≠ 0 := Plane.fourier_ray_ne_zero hq hz i u
  obtain ⟨h1, h2⟩ := ray_exp hq hz i u _ (expo_spec hz hx)
  simp only [build, if_neg hx]
  rw [h1, h2]

theorem build_zero (z : F × F) (H Z : Fin 4 → Fin 4 → ℤ) (k : Fin 4) :
    build z H Z (0 : F × F) k = ∑ j, H j k := by
  simp [build]

end Ray

end RegProd
