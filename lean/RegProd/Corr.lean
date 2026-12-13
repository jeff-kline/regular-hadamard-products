import RegProd.ProdSign

/-! The correlation identity for `prodF` and Proposition 4 (sufficiency and necessity). -/

namespace RegProd

open Finset

section Defs

variable {V G : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup G] [Fintype G]

def aU (U : V → Fin 4 → ℤ) (y : V) : ℤ := ∑ x, ∑ i : Fin 4, U x i * U (x + y) i

def aA (A : G → Fin 4 → ℤ) (v : G) : ℤ := ∑ u, ∑ i : Fin 4, A u i * A (u + v) i

def cU (U : V → Fin 4 → ℤ) (y : V) : ℤ :=
  ∑ x, (U x 1 * U (x + y) 0 - U x 0 * U (x + y) 1 + U x 3 * U (x + y) 2 - U x 2 * U (x + y) 3)

def eA (A : G → Fin 4 → ℤ) (v : G) : ℤ :=
  ∑ u, (A u 2 * A (u + v) 0 - A u 0 * A (u + v) 2 - A u 3 * A (u + v) 1 + A u 1 * A (u + v) 3)

end Defs

section XY

variable {V G : Type*} [AddCommGroup V] [AddCommGroup G]

def X1 (U : V → Fin 4 → ℤ) (y x : V) : ℤ :=
  U x 0 * U (x + y) 0 + U x 1 * U (x + y) 1 + U (-x) 2 * U (-(x + y)) 2 + U (-x) 3 * U (-(x + y)) 3
def X2 (U : V → Fin 4 → ℤ) (y x : V) : ℤ :=
  (U x 1 * U (x + y) 0 - U x 0 * U (x + y) 1) +
    (U (-x) 2 * U (-(x + y)) 3 - U (-x) 3 * U (-(x + y)) 2)
def X3 (U : V → Fin 4 → ℤ) (y x : V) : ℤ :=
  U x 2 * U (x + y) 2 + U x 3 * U (x + y) 3 + U (-x) 0 * U (-(x + y)) 0 + U (-x) 1 * U (-(x + y)) 1
def X4 (U : V → Fin 4 → ℤ) (y x : V) : ℤ :=
  (U x 3 * U (x + y) 2 - U x 2 * U (x + y) 3) +
    (U (-x) 0 * U (-(x + y)) 1 - U (-x) 1 * U (-(x + y)) 0)
def X5 (U : V → Fin 4 → ℤ) (y x : V) : ℤ :=
  (U x 0 * U (x + y) 2 + U x 1 * U (x + y) 3) -
    (U (-x) 2 * U (-(x + y)) 0 + U (-x) 3 * U (-(x + y)) 1)
def X6 (U : V → Fin 4 → ℤ) (y x : V) : ℤ :=
  (U x 1 * U (x + y) 2 - U x 0 * U (x + y) 3) -
    (U (-x) 2 * U (-(x + y)) 1 - U (-x) 3 * U (-(x + y)) 0)
def X7 (U : V → Fin 4 → ℤ) (y x : V) : ℤ :=
  (U x 2 * U (x + y) 0 + U x 3 * U (x + y) 1) -
    (U (-x) 0 * U (-(x + y)) 2 + U (-x) 1 * U (-(x + y)) 3)
def X8 (U : V → Fin 4 → ℤ) (y x : V) : ℤ :=
  (U x 3 * U (x + y) 0 - U x 2 * U (x + y) 1) -
    (U (-x) 0 * U (-(x + y)) 3 - U (-x) 1 * U (-(x + y)) 2)

def Y1 (A : G → Fin 4 → ℤ) (v u : G) : ℤ := A u 0 * A (u + v) 0 + A u 2 * A (u + v) 2
def Y2 (A : G → Fin 4 → ℤ) (v u : G) : ℤ := A u 0 * A (u + v) 2 - A u 2 * A (u + v) 0
def Y3 (A : G → Fin 4 → ℤ) (v u : G) : ℤ := A u 1 * A (u + v) 1 + A u 3 * A (u + v) 3
def Y4 (A : G → Fin 4 → ℤ) (v u : G) : ℤ := A u 3 * A (u + v) 1 - A u 1 * A (u + v) 3
def Y5 (A : G → Fin 4 → ℤ) (v u : G) : ℤ := A u 0 * A (u + v) 1 - A u 2 * A (u + v) 3
def Y6 (A : G → Fin 4 → ℤ) (v u : G) : ℤ := -(A u 0 * A (u + v) 3 + A u 2 * A (u + v) 1)
def Y7 (A : G → Fin 4 → ℤ) (v u : G) : ℤ := A u 1 * A (u + v) 0 - A u 3 * A (u + v) 2
def Y8 (A : G → Fin 4 → ℤ) (v u : G) : ℤ := A u 1 * A (u + v) 2 + A u 3 * A (u + v) 0

def Tt (U : V → Fin 4 → ℤ) (A : G → Fin 4 → ℤ) (y : V) (v : G) (xu : V × G) : ℤ :=
  X1 U y xu.1 * Y1 A v xu.2 + X2 U y xu.1 * Y2 A v xu.2 + X3 U y xu.1 * Y3 A v xu.2 +
    X4 U y xu.1 * Y4 A v xu.2 + X5 U y xu.1 * Y5 A v xu.2 + X6 U y xu.1 * Y6 A v xu.2 +
    X7 U y xu.1 * Y7 A v xu.2 + X8 U y xu.1 * Y8 A v xu.2

theorem pointwise (U : V → Fin 4 → ℤ) (A : G → Fin 4 → ℤ) (y : V) (v : G) (x : V) (u : G) :
    ∑ i : Fin 4, prodF U A (x, u) i * prodF U A (x + y, u + v) i = Tt U A y v (x, u) := by
  simp only [Tt, Fin.sum_univ_four, prodF_0, prodF_1, prodF_2, prodF_3, X1, X2, X3, X4, X5, X6,
    X7, X8, Y1, Y2, Y3, Y4, Y5, Y6, Y7, Y8]
  ring

end XY

section Reflect

variable {V : Type*} [AddCommGroup V] [Fintype V]

theorem refl_sum (y : V) (p q : V → ℤ) :
    ∑ x, p (-x) * q (-(x + y)) = ∑ x, q x * p (x + y) := by
  refine Eq.trans ?_ (sum_reidx (fun x : V => -(x + y)) (fun m => -m - y)
    (fun x => by show -(-(x + y)) - y = x; abel)
    (fun m => by show -(-m - y + y) = m; abel) (fun m => q m * p (m + y)))
  apply Finset.sum_congr rfl
  intro x _
  show p (-x) * q (-(x + y)) = q (-(x + y)) * p (-(x + y) + y)
  have e : -(x + y) + y = -x := by abel
  rw [e]
  ring

theorem R_sum (U : V → Fin 4 → ℤ) (y : V) (i j : Fin 4) :
    ∑ x, U (-x) i * U (-(x + y)) j = ∑ x, U x j * U (x + y) i :=
  refl_sum y (fun x => U x i) (fun x => U x j)

theorem hX1 (U : V → Fin 4 → ℤ) (y : V) : ∑ x, X1 U y x = aU U y := by
  simp only [X1, aU, Fin.sum_univ_four, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [R_sum U y 2 2, R_sum U y 3 3]

theorem hX2 (U : V → Fin 4 → ℤ) (y : V) : ∑ x, X2 U y x = cU U y := by
  simp only [X2, cU, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [R_sum U y 2 3, R_sum U y 3 2]

theorem hX3 (U : V → Fin 4 → ℤ) (y : V) : ∑ x, X3 U y x = aU U y := by
  simp only [X3, aU, Fin.sum_univ_four, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [R_sum U y 0 0, R_sum U y 1 1]

theorem hX4 (U : V → Fin 4 → ℤ) (y : V) : ∑ x, X4 U y x = cU U y := by
  simp only [X4, cU, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [R_sum U y 0 1, R_sum U y 1 0]

theorem hX5 (U : V → Fin 4 → ℤ) (y : V) : ∑ x, X5 U y x = 0 := by
  simp only [X5, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [R_sum U y 2 0, R_sum U y 3 1]

theorem hX6 (U : V → Fin 4 → ℤ) (y : V) : ∑ x, X6 U y x = 0 := by
  simp only [X6, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [R_sum U y 2 1, R_sum U y 3 0]

theorem hX7 (U : V → Fin 4 → ℤ) (y : V) : ∑ x, X7 U y x = 0 := by
  simp only [X7, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [R_sum U y 0 2, R_sum U y 1 3]

theorem hX8 (U : V → Fin 4 → ℤ) (y : V) : ∑ x, X8 U y x = 0 := by
  simp only [X8, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [R_sum U y 0 3, R_sum U y 1 2]

end Reflect

section CorrId

variable {V G : Type*} [AddCommGroup V] [Fintype V] [AddCommGroup G] [Fintype G]

theorem hY13 (A : G → Fin 4 → ℤ) (v : G) :
    ∑ u, Y1 A v u + ∑ u, Y3 A v u = aA A v := by
  simp only [Y1, Y3, aA, Fin.sum_univ_four, Finset.sum_add_distrib] <;> linarith

theorem hY24 (A : G → Fin 4 → ℤ) (v : G) :
    ∑ u, Y2 A v u + ∑ u, Y4 A v u = -eA A v := by
  simp only [Y2, Y4, eA, Finset.sum_add_distrib, Finset.sum_sub_distrib] <;> linarith

theorem corr_identity (U : V → Fin 4 → ℤ) (A : G → Fin 4 → ℤ) (y : V) (v : G) :
    ∑ xu : V × G, ∑ i : Fin 4, prodF U A xu i * prodF U A (xu + (y, v)) i =
      aU U y * aA A v - cU U y * eA A v := by
  have hpt : ∀ xu : V × G, ∑ i : Fin 4, prodF U A xu i * prodF U A (xu + (y, v)) i =
      Tt U A y v xu := by
    rintro ⟨x, u⟩
    exact pointwise U A y v x u
  have hb := sum_bil8 (X1 U y) (X2 U y) (X3 U y) (X4 U y) (X5 U y) (X6 U y) (X7 U y) (X8 U y)
    (Y1 A v) (Y2 A v) (Y3 A v) (Y4 A v) (Y5 A v) (Y6 A v) (Y7 A v) (Y8 A v)
  rw [hX1, hX2, hX3, hX4, hX5, hX6, hX7, hX8] at hb
  calc ∑ xu : V × G, ∑ i : Fin 4, prodF U A xu i * prodF U A (xu + (y, v)) i
      = ∑ xu : V × G, Tt U A y v xu := Finset.sum_congr rfl (fun xu _ => hpt xu)
    _ = _ := hb
    _ = aU U y * aA A v - cU U y * eA A v := by
        linear_combination (aU U y) * hY13 A v + (cU U y) * hY24 A v

end CorrId

section Right

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem eA_eq (A : G → Fin 4 → ℤ) (v : G) :
    eA A v = (∑ x, (A x 0 * A (x - v) 2 - A x 1 * A (x - v) 3)) -
      ∑ x, (A x 0 * A (x + v) 2 - A x 1 * A (x + v) 3) := by
  have h : ∑ u, (A u 2 * A (u + v) 0 - A u 3 * A (u + v) 1) =
      ∑ x, (A x 0 * A (x - v) 2 - A x 1 * A (x - v) 3) := by
    refine Eq.trans ?_ (sum_reidx (fun u : G => u + v) (fun w => w - v)
      (fun x => by show x + v - v = x; abel) (fun x => by show x - v + v = x; abel)
      (fun w => A w 0 * A (w - v) 2 - A w 1 * A (w - v) 3))
    apply Finset.sum_congr rfl
    intro u _
    show A u 2 * A (u + v) 0 - A u 3 * A (u + v) 1 =
      A (u + v) 0 * A (u + v - v) 2 - A (u + v) 1 * A (u + v - v) 3
    have e : u + v - v = u := by abel
    rw [e]
    ring
  have h2 : eA A v = ∑ u, (A u 2 * A (u + v) 0 - A u 3 * A (u + v) 1) -
      ∑ x, (A x 0 * A (x + v) 2 - A x 1 * A (x + v) 3) := by
    unfold eA
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [h2, h]

theorem eA_zero_of_right {A : G → Fin 4 → ℤ} (hR : RightCondition A) (v : G) : eA A v = 0 := by
  rw [eA_eq]
  have h := hR v
  linarith

end Right

section Parity

def Pv (a : Fin 4 → ℤ) : ℤ := a 0 ^ 2 + a 1 ^ 2

theorem par_pt (a b : Fin 4 → ℤ) (ha : IsSignedCoord a) (hb : IsSignedCoord b) :
    ((∑ i : Fin 4, a i * b i) + (a 1 * b 0 - a 0 * b 1 + a 3 * b 2 - a 2 * b 3) +
      (Pv a + Pv b - 2 * (Pv a * Pv b))) % 2 = 1 := by
  have ha' := sc8 ha
  have hb' := sc8 hb
  simp only [Fin.sum_univ_four, Pv]
  rcases ha' with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ |
      ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
  rcases hb' with ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ |
      ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ | ⟨k0, k1, k2, k3⟩ <;>
  simp only [h0, h1, h2, h3, k0, k1, k2, k3] <;> norm_num

theorem sum_odd_mod {ι : Type*} [Fintype ι] (f : ι → ℤ) (h : ∀ x, f x % 2 = 1) :
    (∑ x, f x) % 2 = (Fintype.card ι : ℤ) % 2 := by
  have key : ∀ x, f x = 1 + 2 * (f x / 2) := fun x => by have := h x; omega
  have hs : ∑ x, f x = (Fintype.card ι : ℤ) + 2 * ∑ x, f x / 2 := by
    calc ∑ x, f x = ∑ x, (1 + 2 * (f x / 2)) := Finset.sum_congr rfl (fun x _ => key x)
      _ = (Fintype.card ι : ℤ) + 2 * ∑ x, f x / 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
  omega

variable {V : Type*} [AddCommGroup V] [Fintype V]

def par_term (U : V → Fin 4 → ℤ) (y x : V) : ℤ :=
  (∑ i : Fin 4, U x i * U (x + y) i) +
    (U x 1 * U (x + y) 0 - U x 0 * U (x + y) 1 + U x 3 * U (x + y) 2 - U x 2 * U (x + y) 3) +
    (Pv (U x) + Pv (U (x + y)) - 2 * (Pv (U x) * Pv (U (x + y))))

theorem cU_odd [DecidableEq V] (t : ℕ) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (ht : Odd t) (y : V) (hy : y ≠ 0) : cU U y % 2 = 1 := by
  obtain ⟨hsc, hVc, hsum, hcorr⟩ := id hU
  have h0 : aU U y = 0 := by
    have h := hcorr y
    rw [if_neg hy] at h
    exact h
  have hT : ∑ x : V, par_term U y x =
      aU U y + cU U y + (∑ x, Pv (U x) + ∑ x, Pv (U (x + y)) -
        2 * ∑ x, Pv (U x) * Pv (U (x + y))) := by
    simp only [par_term, aU, cU, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum] <;> ring
  have hodd : (aU U y + cU U y + (∑ x, Pv (U x) + ∑ x, Pv (U (x + y)) -
        2 * ∑ x, Pv (U x) * Pv (U (x + y)))) % 2 = (Fintype.card V : ℤ) % 2 := by
    rw [← hT]
    exact sum_odd_mod (par_term U y) (fun x => par_pt (U x) (U (x + y)) (hsc x) (hsc (x + y)))
  have hP2 : ∑ x, Pv (U (x + y)) = ∑ x, Pv (U x) :=
    sum_reidx (fun x => x + y) (fun x => x - y) (fun x => by show x + y - y = x; abel)
      (fun x => by show x - y + y = x; abel) (fun x => Pv (U x))
  obtain ⟨m, hm⟩ := ht
  obtain ⟨q, hq⟩ : ∃ q : ℤ, (Fintype.card V : ℤ) = 2 * q + 1 :=
    ⟨2 * ((m : ℤ) ^ 2 + m), by rw [hVc, hm]; push_cast; ring⟩
  omega

end Parity

section Prop4

variable {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
  [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem prod_compl (t r : ℕ) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hcard : Fintype.card G = r ^ 2) (hc : IsComplementary A)
    (hR : RightCondition A) : IsComplementary (prodF U A) := by
  obtain ⟨hsc, hVc, hsum, hcorr⟩ := id hU
  rintro ⟨y, v⟩
  rw [corr_identity U A y v]
  have h1 : aU U y = if y = 0 then (t : ℤ) ^ 2 else 0 := hcorr y
  have h2 : aA A v = if v = 0 then 4 * (Fintype.card G : ℤ) else 0 := hc v
  have h3 : eA A v = 0 := eA_zero_of_right hR v
  have hcardV : (Fintype.card (V × G) : ℤ) = (t : ℤ) ^ 2 * (r : ℤ) ^ 2 := by
    have : Fintype.card (V × G) = t ^ 2 * r ^ 2 := by
      rw [Fintype.card_prod, hVc, hcard]
    exact_mod_cast this
  have hcardG : (Fintype.card G : ℤ) = (r : ℤ) ^ 2 := by exact_mod_cast hcard
  rw [h1, h2, h3, hcardV, hcardG]
  by_cases hy : y = 0
  · by_cases hv : v = 0
    · have hyv : ((y, v) : V × G) = 0 := Prod.ext hy hv
      rw [if_pos hy, if_pos hv, if_pos hyv]
      ring
    · simp [hy, hv]
  · simp [hy]

theorem right_of_compl (t r : ℕ) (ht : Odd t) (ht1 : 1 < t) (U : V → Fin 4 → ℤ)
    (hU : IsConcentrated t U) (A : G → Fin 4 → ℤ)
    (hP : IsComplementary (prodF U A)) : RightCondition A := by
  obtain ⟨hsc, hVc, hsum, hcorr⟩ := id hU
  have hnt : 1 < Fintype.card V := by
    rw [hVc]
    nlinarith
  obtain ⟨y0, hy0⟩ := Fintype.exists_ne_of_one_lt_card hnt 0
  have hodd := cU_odd t U hU ht y0 hy0
  have ha0 : aU U y0 = 0 := by
    have h := hcorr y0
    rw [if_neg hy0] at h
    exact h
  have he : ∀ v, eA A v = 0 := by
    intro v
    have h := hP (y0, v)
    rw [corr_identity U A y0 v] at h
    have hne : ¬ ((y0, v) : V × G) = 0 := fun h' => hy0 (congrArg Prod.fst h')
    rw [if_neg hne, ha0] at h
    have h2 : cU U y0 * eA A v = 0 := by linear_combination (-1 : ℤ) * h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      omega
    · exact h3
  intro s
  have h := eA_eq A s
  rw [he s] at h
  linarith

end Prop4

end RegProd
