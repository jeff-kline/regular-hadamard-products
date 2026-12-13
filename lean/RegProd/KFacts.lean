import RegProd.Lines

/-! Skewness of `K` and `(K²)₀₀ = -q`, from `T` antisymmetry and `C² = -q`. -/

noncomputable section

namespace RegProd

open Finset

section KFacts

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {z : F × F}

/-- Indicator vector of a coordinate. -/
def ind (a : Fin 4) : Fin 4 → ℤ := fun j => if j = a then 1 else 0

theorem V1 (hq : Fintype.card F % 8 = 3) (i : ℕ) (h : Fin 4 → ℤ) :
    ∑ i'' : Fin (Fintype.card F + 1),
      Tfun z i i'' * ((-1 : ℤ) ^ ((i'' : ℕ) / 4) * h (jidx i'')) =
    ∑ j : Fin 4, h j * Sfun z i j := by
  have hn : Fintype.card F + 1 = 4 * ((Fintype.card F + 1) / 4) := by omega
  calc ∑ i'' : Fin (Fintype.card F + 1),
        Tfun z i i'' * ((-1 : ℤ) ^ ((i'' : ℕ) / 4) * h (jidx i''))
      = ∑ i'' : Fin (Fintype.card F + 1),
          (-1 : ℤ) ^ ((i'' : ℕ) / 4) * Tfun z i i'' * h (jidx i'') :=
        Finset.sum_congr rfl (fun _ _ => by ring)
    _ = ∑ j : Fin 4, h j * Sfun z i j :=
        BL1 (Fintype.card F + 1) ((Fintype.card F + 1) / 4) hn (Tfun z i) h

def Qsum (z : F × F) (h1 h2 : Fin 4 → ℤ) : ℤ :=
  ∑ i' : Fin (Fintype.card F + 1), ∑ i'' : Fin (Fintype.card F + 1),
    ((-1 : ℤ) ^ ((i' : ℕ) / 4) * h1 (jidx i')) * Tfun z i' i'' *
      ((-1 : ℤ) ^ ((i'' : ℕ) / 4) * h2 (jidx i''))

theorem Qsum_swap (hq : Fintype.card F % 8 = 3) (h1 h2 : Fin 4 → ℤ) :
    Qsum z h1 h2 = - Qsum z h2 h1 := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  unfold Qsum
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [T_antisymm hq4 (x : ℕ) (y : ℕ)]
  ring

theorem Qsum_eq (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (h1 h2 : Fin 4 → ℤ) :
    Qsum z h1 h2 = (((Fintype.card F + 1) / 4 : ℕ) : ℤ) *
      ∑ a : Fin 4, h1 a * ∑ b : Fin 4, h2 b * Sfun z a b := by
  have hn : Fintype.card F + 1 = 4 * ((Fintype.card F + 1) / 4) := by omega
  have step : ∀ i' : Fin (Fintype.card F + 1),
      ∑ i'' : Fin (Fintype.card F + 1),
        ((-1 : ℤ) ^ ((i' : ℕ) / 4) * h1 (jidx i')) * Tfun z i' i'' *
          ((-1 : ℤ) ^ ((i'' : ℕ) / 4) * h2 (jidx i'')) =
      (fun a : Fin 4 => h1 a * ∑ b : Fin 4, h2 b * Sfun z a b) (jidx i') := by
    intro i'
    have e1 : ∑ i'' : Fin (Fintype.card F + 1),
        ((-1 : ℤ) ^ ((i' : ℕ) / 4) * h1 (jidx i')) * Tfun z i' i'' *
          ((-1 : ℤ) ^ ((i'' : ℕ) / 4) * h2 (jidx i'')) =
        ((-1 : ℤ) ^ ((i' : ℕ) / 4) * h1 (jidx i')) *
          ∑ i'' : Fin (Fintype.card F + 1),
            Tfun z i' i'' * ((-1 : ℤ) ^ ((i'' : ℕ) / 4) * h2 (jidx i'')) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [e1, V1 hq (i' : ℕ) h2]
    have hS : ∀ b : Fin 4, Sfun z (i' : ℕ) b =
        (-1 : ℤ) ^ ((i' : ℕ) / 4) * Sfun z (jidx (i' : ℕ)) b := fun b => S_reduce hq hz _ _
    have e2 : ∑ b : Fin 4, h2 b * Sfun z (i' : ℕ) b =
        (-1 : ℤ) ^ ((i' : ℕ) / 4) * ∑ b : Fin 4, h2 b * Sfun z (jidx (i' : ℕ)) b := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun b _ => by rw [hS b]; ring)
    rw [e2]
    have hs : (-1 : ℤ) ^ ((i' : ℕ) / 4) * (-1 : ℤ) ^ ((i' : ℕ) / 4) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    show _ = h1 (jidx (i' : ℕ)) * ∑ b : Fin 4, h2 b * Sfun z (jidx (i' : ℕ)) b
    linear_combination (h1 (jidx (i' : ℕ)) * ∑ b : Fin 4, h2 b * Sfun z (jidx (i' : ℕ)) b) * hs
  unfold Qsum
  rw [Finset.sum_congr rfl (fun i' _ => step i')]
  exact BL_count (Fintype.card F + 1) ((Fintype.card F + 1) / 4) hn
    (fun a : Fin 4 => h1 a * ∑ b : Fin 4, h2 b * Sfun z a b)

theorem ind_sum (a b : Fin 4) :
    ∑ a' : Fin 4, ind a a' * ∑ b' : Fin 4, ind b b' * Sfun z a' b' = Sfun z a b := by
  simp [ind]

theorem S_skew (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (a b : Fin 4) :
    Sfun z a b = - Sfun z b a := by
  have h1 := Qsum_eq hq hz (ind a) (ind b)
  have h2 := Qsum_eq hq hz (ind b) (ind a)
  have h3 := Qsum_swap (z := z) hq (ind a) (ind b)
  rw [h1, h2, ind_sum, ind_sum] at h3
  have hm0 : ((((Fintype.card F + 1) / 4 : ℕ)) : ℤ) ≠ 0 := by
    have : 0 < (Fintype.card F + 1) / 4 := by omega
    exact_mod_cast this.ne'
  exact mul_left_cancel₀ hm0 (by linarith)

theorem K_skew (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) (a b : Fin 4) :
    Kmat z a b = - Kmat z b a := by
  rw [Kmat_eq_S hq hz, Kmat_eq_S hq hz]
  exact S_skew hq hz a b

theorem K_sq00 (hq : Fintype.card F % 8 = 3) (hz : Plane.IsGen z) :
    ∑ j : Fin 4, Kmat z 0 j * Kmat z j 0 = -(Fintype.card F : ℤ) := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hn : Fintype.card F + 1 = 4 * ((Fintype.card F + 1) / 4) := by omega
  have hCm := Plane.Cmat_mul_self_of_lines hq4 (z := z) (Plane.gpow_lines_plane hq4 hz)
    (Plane.gpow_card_add_one_plane hq4 hz)
  have hC : ∀ i i'' : Fin (Fintype.card F + 1),
      ∑ i' : Fin (Fintype.card F + 1), Tfun z i i' * Tfun z i' i'' =
        if i = i'' then -(Fintype.card F : ℤ) else 0 := by
    intro i i''
    have h := congrFun (congrFun hCm i) i''
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at h
    have e : ∀ a b : Fin (Fintype.card F + 1), Tfun z a b = Plane.Cmat z a b := fun _ _ => rfl
    simp only [e]
    rw [h]
    split_ifs <;> simp
  let v : Fin (Fintype.card F + 1) → ℤ := fun i => (-1 : ℤ) ^ ((i : ℕ) / 4) * ind 0 (jidx i)
  have hCv : ∀ i' : Fin (Fintype.card F + 1),
      ∑ i'' : Fin (Fintype.card F + 1), Tfun z i' i'' * v i'' = Sfun z i' 0 := by
    intro i'
    have h := V1 (z := z) hq (i' : ℕ) (ind 0)
    have h' : ∑ i'' : Fin (Fintype.card F + 1), Tfun z i' i'' * v i'' =
        ∑ j : Fin 4, ind 0 j * Sfun z i' j := h
    rw [h']
    simp [ind]
  have hCC : ∀ i : Fin (Fintype.card F + 1),
      ∑ i' : Fin (Fintype.card F + 1), Tfun z i i' * Sfun z i' 0 = -(Fintype.card F : ℤ) * v i := by
    intro i
    calc ∑ i' : Fin (Fintype.card F + 1), Tfun z i i' * Sfun z i' 0
        = ∑ i' : Fin (Fintype.card F + 1), Tfun z i i' *
            ∑ i'' : Fin (Fintype.card F + 1), Tfun z i' i'' * v i'' := by
          refine Finset.sum_congr rfl (fun i' _ => ?_)
          rw [hCv i']
      _ = ∑ i' : Fin (Fintype.card F + 1), ∑ i'' : Fin (Fintype.card F + 1),
            Tfun z i i' * (Tfun z i' i'' * v i'') := by
          simp only [Finset.mul_sum]
      _ = ∑ i'' : Fin (Fintype.card F + 1), ∑ i' : Fin (Fintype.card F + 1),
            Tfun z i i' * (Tfun z i' i'' * v i'') := Finset.sum_comm
      _ = ∑ i'' : Fin (Fintype.card F + 1),
            (∑ i' : Fin (Fintype.card F + 1), Tfun z i i' * Tfun z i' i'') * v i'' := by
          refine Finset.sum_congr rfl (fun i'' _ => ?_)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = ∑ i'' : Fin (Fintype.card F + 1),
            (if i = i'' then -(Fintype.card F : ℤ) else 0) * v i'' := by
          refine Finset.sum_congr rfl (fun i'' _ => ?_)
          rw [hC i i'']
      _ = -(Fintype.card F : ℤ) * v i := by
          simp [ite_mul]
  have h0 := hCC ⟨0, Nat.succ_pos _⟩
  have hv0 : v ⟨0, Nat.succ_pos _⟩ = 1 := by
    show (-1 : ℤ) ^ (0 / 4) * ind 0 (jidx 0) = 1
    have hj : jidx 0 = 0 := Fin.ext (by show 0 % 4 = 0; rfl)
    rw [hj]
    simp [ind]
  rw [hv0] at h0
  have h3 : ∑ i' : Fin (Fintype.card F + 1), Tfun z 0 i' * Sfun z i' 0 =
      ∑ j : Fin 4, Sfun z j 0 * Sfun z 0 j := by
    have hB := BL1 (Fintype.card F + 1) ((Fintype.card F + 1) / 4) hn (Tfun z 0)
      (fun j : Fin 4 => Sfun z j 0)
    calc ∑ i' : Fin (Fintype.card F + 1), Tfun z 0 i' * Sfun z i' 0
        = ∑ i' : Fin (Fintype.card F + 1),
            (-1 : ℤ) ^ ((i' : ℕ) / 4) * Tfun z 0 i' * Sfun z (jidx (i' : ℕ)) 0 := by
          refine Finset.sum_congr rfl (fun i' _ => ?_)
          have hS : Sfun z (i' : ℕ) 0 =
              (-1 : ℤ) ^ ((i' : ℕ) / 4) * Sfun z (jidx (i' : ℕ)) 0 := S_reduce hq hz _ _
          rw [hS]
          ring
      _ = ∑ j : Fin 4, Sfun z j 0 * Sfun z 0 j := hB
  have h4 : ∑ j : Fin 4, Sfun z j 0 * Sfun z 0 j = -(Fintype.card F : ℤ) := by
    rw [← h3]
    have h00 : ∑ i' : Fin (Fintype.card F + 1), Tfun z 0 i' * Sfun z i' 0 =
        -(Fintype.card F : ℤ) * 1 := h0
    rw [h00]
    ring
  calc ∑ j : Fin 4, Kmat z 0 j * Kmat z j 0
      = ∑ j : Fin 4, Sfun z j 0 * Sfun z 0 j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Kmat_eq_S hq hz, Kmat_eq_S hq hz]
        show Sfun z 0 j * Sfun z j 0 = _
        ring
    _ = -(Fintype.card F : ℤ) := h4

end KFacts

end RegProd
