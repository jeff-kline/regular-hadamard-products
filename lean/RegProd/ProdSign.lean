import RegProd.Reidx

/-! Component formulas for `prodF`, and Proposition 4 (sign and sum part). -/

namespace RegProd

open Finset

def SC8 (a0 a1 a2 a3 : ℤ) : Prop :=
  (a0 = 1 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0) ∨ (a0 = -1 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0) ∨
  (a0 = 0 ∧ a1 = 1 ∧ a2 = 0 ∧ a3 = 0) ∨ (a0 = 0 ∧ a1 = -1 ∧ a2 = 0 ∧ a3 = 0) ∨
  (a0 = 0 ∧ a1 = 0 ∧ a2 = 1 ∧ a3 = 0) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = -1 ∧ a3 = 0) ∨
  (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 1) ∨ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = -1)

theorem sc8 {a : Fin 4 → ℤ} (h : IsSignedCoord a) : SC8 (a 0) (a 1) (a 2) (a 3) := by
  obtain ⟨i, hi, hz⟩ := h
  unfold SC8
  fin_cases i
  · have h1 := hz 1 (by decide)
    have h2 := hz 2 (by decide)
    have h3 := hz 3 (by decide)
    rcases hi with hi | hi
    · exact Or.inl ⟨hi, h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨hi, h1, h2, h3⟩)
  · have h0 := hz 0 (by decide)
    have h2 := hz 2 (by decide)
    have h3 := hz 3 (by decide)
    rcases hi with hi | hi
    · exact Or.inr (Or.inr (Or.inl ⟨h0, hi, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, hi, h2, h3⟩)))
  · have h0 := hz 0 (by decide)
    have h1 := hz 1 (by decide)
    have h3 := hz 3 (by decide)
    rcases hi with hi | hi
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, hi, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, hi, h3⟩)))))
  · have h0 := hz 0 (by decide)
    have h1 := hz 1 (by decide)
    have h2 := hz 2 (by decide)
    rcases hi with hi | hi
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, hi⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, hi⟩))))))

theorem pm_lin {a0 a1 a2 a3 b0 b1 b2 b3 : ℤ} (ha : SC8 a0 a1 a2 a3)
    (hb0 : b0 = 1 ∨ b0 = -1) (hb1 : b1 = 1 ∨ b1 = -1) (hb2 : b2 = 1 ∨ b2 = -1)
    (hb3 : b3 = 1 ∨ b3 = -1) :
    a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = 1 ∨ a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = -1 := by
  rcases ha with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
  rcases hb0 with h4 | h4 <;> rcases hb1 with h5 | h5 <;> rcases hb2 with h6 | h6 <;>
  rcases hb3 with h7 | h7 <;> subst_vars <;> norm_num

section Components

variable {V G : Type*} [Neg V] (U : V → Fin 4 → ℤ) (A : G → Fin 4 → ℤ) (x : V) (u : G)

theorem prodF_0 :
    prodF U A (x, u) 0 =
      U x 0 * A u 0 + U x 1 * (-A u 2) + U x 2 * A u 1 + U x 3 * A u 3 := by
  simp [prodF, gconj, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_neg, Zsqrtd.im_neg] <;> ring

theorem prodF_1 :
    prodF U A (x, u) 1 =
      U (-x) 0 * A u 1 + U (-x) 1 * (-A u 3) + U (-x) 2 * (-A u 0) + U (-x) 3 * (-A u 2) := by
  simp [prodF, gconj, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_neg, Zsqrtd.im_neg] <;> ring

theorem prodF_2 :
    prodF U A (x, u) 2 =
      U x 0 * A u 2 + U x 1 * A u 0 + U x 2 * (-A u 3) + U x 3 * A u 1 := by
  simp [prodF, gconj, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_neg, Zsqrtd.im_neg] <;> ring

theorem prodF_3 :
    prodF U A (x, u) 3 =
      U (-x) 0 * A u 3 + U (-x) 1 * A u 1 + U (-x) 2 * A u 2 + U (-x) 3 * (-A u 0) := by
  simp [prodF, gconj, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
    Zsqrtd.re_neg, Zsqrtd.im_neg] <;> ring

end Components

theorem prodF_sign {V G : Type*} [Neg V] {U : V → Fin 4 → ℤ} {A : G → Fin 4 → ℤ}
    (hsc : ∀ x, IsSignedCoord (U x)) (hA : IsSign A) : IsSign (prodF U A) := by
  rintro ⟨x, u⟩ i
  have s0 : prodF U A (x, u) 0 = 1 ∨ prodF U A (x, u) 0 = -1 := by
    rw [prodF_0]
    exact pm_lin (sc8 (hsc x)) (hA u 0) (pm_neg (hA u 2)) (hA u 1) (hA u 3)
  have s1 : prodF U A (x, u) 1 = 1 ∨ prodF U A (x, u) 1 = -1 := by
    rw [prodF_1]
    exact pm_lin (sc8 (hsc (-x))) (hA u 1) (pm_neg (hA u 3)) (pm_neg (hA u 0)) (pm_neg (hA u 2))
  have s2 : prodF U A (x, u) 2 = 1 ∨ prodF U A (x, u) 2 = -1 := by
    rw [prodF_2]
    exact pm_lin (sc8 (hsc x)) (hA u 2) (hA u 0) (pm_neg (hA u 3)) (hA u 1)
  have s3 : prodF U A (x, u) 3 = 1 ∨ prodF U A (x, u) 3 = -1 := by
    rw [prodF_3]
    exact pm_lin (sc8 (hsc (-x))) (hA u 3) (hA u 1) (hA u 2) (pm_neg (hA u 0))
  fin_cases i
  exacts [s0, s1, s2, s3]

/-- Bilinear splitting of a sum over a product, four terms. -/
theorem sum_bil4 {V G : Type*} [Fintype V] [Fintype G]
    (f1 f2 f3 f4 : V → ℤ) (g1 g2 g3 g4 : G → ℤ) :
    ∑ xu : V × G, (f1 xu.1 * g1 xu.2 + f2 xu.1 * g2 xu.2 + f3 xu.1 * g3 xu.2 + f4 xu.1 * g4 xu.2) =
      (∑ x, f1 x) * (∑ u, g1 u) + (∑ x, f2 x) * (∑ u, g2 u) +
      (∑ x, f3 x) * (∑ u, g3 u) + (∑ x, f4 x) * (∑ u, g4 u) := by
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Bilinear splitting of a sum over a product, eight terms. -/
theorem sum_bil8 {V G : Type*} [Fintype V] [Fintype G]
    (f1 f2 f3 f4 f5 f6 f7 f8 : V → ℤ) (g1 g2 g3 g4 g5 g6 g7 g8 : G → ℤ) :
    ∑ xu : V × G, (f1 xu.1 * g1 xu.2 + f2 xu.1 * g2 xu.2 + f3 xu.1 * g3 xu.2 + f4 xu.1 * g4 xu.2 +
      f5 xu.1 * g5 xu.2 + f6 xu.1 * g6 xu.2 + f7 xu.1 * g7 xu.2 + f8 xu.1 * g8 xu.2) =
      (∑ x, f1 x) * (∑ u, g1 u) + (∑ x, f2 x) * (∑ u, g2 u) +
      (∑ x, f3 x) * (∑ u, g3 u) + (∑ x, f4 x) * (∑ u, g4 u) +
      (∑ x, f5 x) * (∑ u, g5 u) + (∑ x, f6 x) * (∑ u, g6 u) +
      (∑ x, f7 x) * (∑ u, g7 u) + (∑ x, f8 x) * (∑ u, g8 u) := by
  simp only [Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem conc_sum_apply {V : Type*} [Fintype V] {t : ℕ} {U : V → Fin 4 → ℤ}
    (h : ∑ x, U x = (t : ℤ) • (Pi.single 0 1 : Fin 4 → ℤ)) (j : Fin 4) :
    ∑ x, U x j = if j = 0 then (t : ℤ) else 0 := by
  have h1 := congrFun h j
  rw [Finset.sum_apply] at h1
  rw [h1]
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [hj]

theorem prodF_sum {V G : Type*} [AddCommGroup V] [Fintype V] [Fintype G] {t : ℕ}
    {U : V → Fin 4 → ℤ} {A : G → Fin 4 → ℤ}
    (hsum : ∑ x, U x = (t : ℤ) • (Pi.single 0 1 : Fin 4 → ℤ)) (r : ℤ)
    (hA : ∀ i, ∑ u, A u i = r) (i : Fin 4) :
    ∑ xu : V × G, prodF U A xu i = (t : ℤ) * r := by
  have s0 : ∑ x, U x 0 = (t : ℤ) := by
    have h := conc_sum_apply hsum 0
    rw [if_pos (rfl : (0 : Fin 4) = 0)] at h
    exact h
  have s1 : ∑ x, U x 1 = 0 := by
    have h := conc_sum_apply hsum 1
    rw [if_neg (by decide : ¬ ((1 : Fin 4) = 0))] at h
    exact h
  have s2 : ∑ x, U x 2 = 0 := by
    have h := conc_sum_apply hsum 2
    rw [if_neg (by decide : ¬ ((2 : Fin 4) = 0))] at h
    exact h
  have s3 : ∑ x, U x 3 = 0 := by
    have h := conc_sum_apply hsum 3
    rw [if_neg (by decide : ¬ ((3 : Fin 4) = 0))] at h
    exact h
  have sneg : ∀ j, ∑ x, U (-x) j = ∑ x, U x j := fun j =>
    sum_reidx (fun x => -x) (fun x => -x) (fun x => neg_neg x) (fun x => neg_neg x)
      (fun x => U x j)
  have e0 : ∑ xu : V × G, prodF U A xu 0 = (t : ℤ) * r := by
    have h := sum_bil4 (fun x => U x 0) (fun x => U x 1) (fun x => U x 2) (fun x => U x 3)
      (fun u => A u 0) (fun u => -A u 2) (fun u => A u 1) (fun u => A u 3)
    calc ∑ xu : V × G, prodF U A xu 0
        = ∑ xu : V × G, (U xu.1 0 * A xu.2 0 + U xu.1 1 * (-A xu.2 2) +
            U xu.1 2 * A xu.2 1 + U xu.1 3 * A xu.2 3) :=
          Finset.sum_congr rfl (fun xu _ => prodF_0 U A xu.1 xu.2)
      _ = _ := h
      _ = (t : ℤ) * r := by
          simp only [Finset.sum_neg_distrib, s0, s1, s2, s3, hA]
          ring
  have e1 : ∑ xu : V × G, prodF U A xu 1 = (t : ℤ) * r := by
    have h := sum_bil4 (fun x => U (-x) 0) (fun x => U (-x) 1) (fun x => U (-x) 2)
      (fun x => U (-x) 3)
      (fun u => A u 1) (fun u => -A u 3) (fun u => -A u 0) (fun u => -A u 2)
    calc ∑ xu : V × G, prodF U A xu 1
        = ∑ xu : V × G, (U (-xu.1) 0 * A xu.2 1 + U (-xu.1) 1 * (-A xu.2 3) +
            U (-xu.1) 2 * (-A xu.2 0) + U (-xu.1) 3 * (-A xu.2 2)) :=
          Finset.sum_congr rfl (fun xu _ => prodF_1 U A xu.1 xu.2)
      _ = _ := h
      _ = (t : ℤ) * r := by
          simp only [Finset.sum_neg_distrib, sneg, s0, s1, s2, s3, hA]
          ring
  have e2 : ∑ xu : V × G, prodF U A xu 2 = (t : ℤ) * r := by
    have h := sum_bil4 (fun x => U x 0) (fun x => U x 1) (fun x => U x 2) (fun x => U x 3)
      (fun u => A u 2) (fun u => A u 0) (fun u => -A u 3) (fun u => A u 1)
    calc ∑ xu : V × G, prodF U A xu 2
        = ∑ xu : V × G, (U xu.1 0 * A xu.2 2 + U xu.1 1 * A xu.2 0 +
            U xu.1 2 * (-A xu.2 3) + U xu.1 3 * A xu.2 1) :=
          Finset.sum_congr rfl (fun xu _ => prodF_2 U A xu.1 xu.2)
      _ = _ := h
      _ = (t : ℤ) * r := by
          simp only [Finset.sum_neg_distrib, s0, s1, s2, s3, hA]
          ring
  have e3 : ∑ xu : V × G, prodF U A xu 3 = (t : ℤ) * r := by
    have h := sum_bil4 (fun x => U (-x) 0) (fun x => U (-x) 1) (fun x => U (-x) 2)
      (fun x => U (-x) 3)
      (fun u => A u 3) (fun u => A u 1) (fun u => A u 2) (fun u => -A u 0)
    calc ∑ xu : V × G, prodF U A xu 3
        = ∑ xu : V × G, (U (-xu.1) 0 * A xu.2 3 + U (-xu.1) 1 * A xu.2 1 +
            U (-xu.1) 2 * A xu.2 2 + U (-xu.1) 3 * (-A xu.2 0)) :=
          Finset.sum_congr rfl (fun xu _ => prodF_3 U A xu.1 xu.2)
      _ = _ := h
      _ = (t : ℤ) * r := by
          simp only [Finset.sum_neg_distrib, sneg, s0, s1, s2, s3, hA]
          ring
  fin_cases i
  exacts [e0, e1, e2, e3]

end RegProd
