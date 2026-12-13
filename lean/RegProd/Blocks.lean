import RegProd.Build
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

/-! Block decomposition of sums over `Fin (4 m)` by residue and quotient mod 4. -/

namespace RegProd

open Finset

theorem alt_sum_odd {R : Type*} [CommRing R] {m : ℕ} (hm : Odd m) :
    ∑ l ∈ range m, (-1 : R) ^ l = 1 := by
  obtain ⟨t, rfl⟩ := hm
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = 2 * t + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have h1 : (-1 : R) ^ (2 * t + 1) = -1 := Odd.neg_one_pow ⟨t, rfl⟩
    have h2 : (-1 : R) ^ (2 * t + 1 + 1) = 1 := by rw [pow_succ, h1]; simp
    rw [h1, h2]; ring

theorem BL1r {R : Type*} [CommRing R] (g : ℕ → R) (h : Fin 4 → R) (m : ℕ) :
    ∑ i ∈ range (4 * m), (-1 : R) ^ (i / 4) * g i * h (jidx i) =
      ∑ j : Fin 4, h j * ∑ l ∈ range m, (-1 : R) ^ l * g ((j : ℕ) + 4 * l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have e3 : 4 * m + 1 + 1 + 1 = 3 + 4 * m := by omega
    have e2 : 4 * m + 1 + 1 = 2 + 4 * m := by omega
    have e1 : 4 * m + 1 = 1 + 4 * m := by omega
    rw [e3, e2, e1]
    have d0 : 4 * m / 4 = m := by omega
    have d1 : (1 + 4 * m) / 4 = m := by omega
    have d2 : (2 + 4 * m) / 4 = m := by omega
    have d3 : (3 + 4 * m) / 4 = m := by omega
    have j0 : jidx (4 * m) = 0 := Fin.ext (by show 4 * m % 4 = 0; omega)
    have j1 : jidx (1 + 4 * m) = 1 := Fin.ext (by show (1 + 4 * m) % 4 = 1; omega)
    have j2 : jidx (2 + 4 * m) = 2 := Fin.ext (by show (2 + 4 * m) % 4 = 2; omega)
    have j3 : jidx (3 + 4 * m) = 3 := Fin.ext (by show (3 + 4 * m) % 4 = 3; omega)
    rw [d0, d1, d2, d3, j0, j1, j2, j3]
    simp only [Fin.sum_univ_four, Finset.sum_range_succ, mul_add]
    first
      | (simp; ring)
      | (simp; done)
      | ring

theorem BL1 {R : Type*} [CommRing R] (n m : ℕ) (hn : n = 4 * m) (g : ℕ → R) (h : Fin 4 → R) :
    ∑ i : Fin n, (-1 : R) ^ ((i : ℕ) / 4) * g i * h (jidx i) =
      ∑ j : Fin 4, h j * ∑ l ∈ range m, (-1 : R) ^ l * g ((j : ℕ) + 4 * l) := by
  subst hn
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => (-1 : R) ^ (i / 4) * g i * h (jidx i)) (4 * m)).trans
    (BL1r g h m)

theorem BL_one {R : Type*} [CommRing R] (n m : ℕ) (hn : n = 4 * m) (hm : Odd m)
    (h : Fin 4 → R) :
    ∑ i : Fin n, (-1 : R) ^ ((i : ℕ) / 4) * h (jidx i) = ∑ j, h j := by
  have := BL1 n m hn (fun _ => (1 : R)) h
  simp only [mul_one] at this
  rw [this]
  simp [alt_sum_odd hm]

/-- Summing a function of `i mod 4` over `Fin (4 m)` multiplies the sum over `Fin 4` by `m`. -/
theorem BL_count {R : Type*} [CommRing R] (n m : ℕ) (hn : n = 4 * m) (Φ : Fin 4 → R) :
    ∑ i : Fin n, Φ (jidx i) = (m : R) * ∑ j, Φ j := by
  have h := BL1 n m hn (fun i => (-1 : R) ^ (i / 4)) Φ
  have e1 : ∀ i : Fin n, (-1 : R) ^ ((i : ℕ) / 4) * (-1 : R) ^ ((i : ℕ) / 4) * Φ (jidx i) =
      Φ (jidx i) := by
    intro i
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have e2 : ∀ j : Fin 4, ∑ l ∈ range m, (-1 : R) ^ l * (-1 : R) ^ (((j : ℕ) + 4 * l) / 4) = m := by
    intro j
    have hj := j.isLt
    have : ∀ l : ℕ, ((j : ℕ) + 4 * l) / 4 = l := fun l => by omega
    simp only [this]
    have e3 : ∀ l ∈ range m, (-1 : R) ^ l * (-1 : R) ^ l = 1 := by
      intro l _
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    rw [Finset.sum_congr rfl e3]
    simp
  simp only [e1] at h
  rw [h]
  simp only [e2]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem alt_shift {g : ℕ → ℤ} {m : ℕ} (hm : Odd m) (hg : ∀ n, g (n + 4 * m) = -g n) (n : ℕ) :
    ∑ l ∈ range m, (-1 : ℤ) ^ l * g (n + 4 + 4 * l) = -∑ l ∈ range m, (-1 : ℤ) ^ l * g (n + 4 * l) := by
  have h1 := Finset.sum_range_succ' (fun l => (-1 : ℤ) ^ l * g (n + 4 * l)) m
  have h2 := Finset.sum_range_succ (fun l => (-1 : ℤ) ^ l * g (n + 4 * l)) m
  have hmm : (-1 : ℤ) ^ m = -1 := hm.neg_one_pow
  have e : ∀ l : ℕ, (-1 : ℤ) ^ (l + 1) * g (n + 4 * (l + 1)) =
      -((-1 : ℤ) ^ l * g (n + 4 + 4 * l)) := by
    intro l
    rw [pow_succ, show n + 4 * (l + 1) = n + 4 + 4 * l by ring]
    ring
  try beta_reduce at h1 h2
  simp only [e, Finset.sum_neg_distrib] at h1
  rw [hmm, hg n] at h2
  simp only [pow_zero, mul_zero, add_zero, one_mul] at h1
  linarith

end RegProd
