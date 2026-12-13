import RegProd.KShape
import RegProd.PlaneFourier
import RegProd.Fourier5
import RegProd.Ray

/-! The two inputs of Lemma 6: the right factor `A` and the left factor `U`. -/

noncomputable section

namespace RegProd

open Finset

section Inputs

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The `k`-th entry of row `j` of `K Z`. -/
def tz (z : F × F) (Z : Fin 4 → Fin 4 → ℤ) (j k : Fin 4) : ℤ :=
  ∑ i' : Fin 4, Kmat z j i' * Z i' k

theorem eta_sq_one (u : Fˣ) : Plane.eta (u : F) ^ 2 = 1 := by
  unfold Plane.eta
  exact quadraticChar_sq_one u.ne_zero

theorem eta_pm (u : Fˣ) : Plane.eta (u : F) = 1 ∨ Plane.eta (u : F) = -1 := by
  have h := eta_sq_one u
  have h2 : (Plane.eta (u : F) - 1) * (Plane.eta (u : F) + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; linarith
  · right; linarith

theorem build2_ray (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : Plane.IsGen z)
    (P M : Fin 4 → Fin 4 → ℤ) (i : Fin (Fintype.card F + 1)) (u : Fˣ) (k : Fin 4) :
    build2 z P M ((u : F) • Plane.gpow z i) k =
      (-1) ^ ((i : ℕ) / 4) *
        (if Plane.eta (u : F) = 1 then P (jidx i) k else M (jidx i) k) := by
  have hx : (u : F) • Plane.gpow z i ≠ 0 := Plane.fourier_ray_ne_zero hq hz i u
  obtain ⟨h1, h2⟩ := ray_exp hq hz i u _ (expo_spec hz hx)
  simp only [build2, if_neg hx]
  rw [h1]
  congr 1
  by_cases he : Even (Plane.expo z ((u : F) • Plane.gpow z i) / (Fintype.card F + 1))
  · have h3 : Plane.eta (u : F) = 1 := by rw [← h2]; exact he.neg_one_pow
    rw [if_pos he, if_pos h3]
  · have h3 : Plane.eta (u : F) = -1 := by
      rw [← h2]; exact (Nat.not_even_iff_odd.mp he).neg_one_pow
    have h4 : ¬ (Plane.eta (u : F) = 1) := by rw [h3]; norm_num
    rw [if_neg he, if_neg h4]

theorem tabPM_aux : ∀ j k : Fin 4, 2 * tabP j k = tabY j k + tabX j k ∧
    2 * tabM j k = tabY j k - tabX j k ∧ tabP j k + tabM j k = tabY j k := by
  intro j k
  first
    | decide
    | (fin_cases j <;> fin_cases k <;> simp [tabP, tabM, tabY, tabX] <;> omega)

theorem tabY_colsum : ∀ k : Fin 4, ∑ j, tabY j k = if k = 0 then 2 else 0 := by
  intro k
  first
    | (fin_cases k <;> simp [Fin.sum_univ_four, tabY]; done)
    | decide

theorem tabB_colsum : ∀ k : Fin 4, ∑ j, tabB j k = 1 := by
  intro k
  first
    | (fin_cases k <;> simp [Fin.sum_univ_four, tabB]; done)
    | decide

theorem tabP_coord : ∀ j : Fin 4, IsSignedCoord (tabP j) := by
  intro j
  unfold IsSignedCoord
  revert j
  first
    | decide
    | (intro j; fin_cases j <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ, tabP, tabY, tabX])

theorem tabM_coord : ∀ j : Fin 4, IsSignedCoord (tabM j) := by
  intro j
  unfold IsSignedCoord
  revert j
  first
    | decide
    | (intro j; fin_cases j <;> simp [Fin.exists_fin_succ, Fin.forall_fin_succ, tabM, tabY, tabX])

theorem tabBT_sign : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ j k : Fin 4,
    tabB j k + s * tabT j k = 1 ∨ tabB j k + s * tabT j k = -1 := by
  rintro s (rfl | rfl) j k
  · first
      | decide
      | (fin_cases j <;> fin_cases k <;> simp [tabB, tabT])
  · first
      | decide
      | (fin_cases j <;> fin_cases k <;> simp [tabB, tabT])

theorem isSignedCoord_mul_sign (e : ℤ) (he : e = 1 ∨ e = -1) {v : Fin 4 → ℤ}
    (hv : IsSignedCoord v) : IsSignedCoord (fun k => e * v k) := by
  obtain ⟨i, hi, hr⟩ := hv
  refine ⟨i, ?_, fun j hj => by simp [hr j hj]⟩
  rcases he with rfl | rfl <;> rcases hi with h | h <;> simp [h]

theorem two_Ufac (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : Plane.IsGen z)
    (x : F × F) (k : Fin 4) : 2 * Ufac z x k = build z tabY tabX x k := by
  by_cases hx : x = 0
  · subst hx
    have e : Ufac z 0 k = (∑ j, (tabP j k + tabM j k)) / 2 := by
      simp [Ufac, build2]
    have e2 : ∑ j, (tabP j k + tabM j k) = ∑ j, tabY j k :=
      Finset.sum_congr rfl (fun j _ => (tabPM_aux j k).2.2)
    rw [e, e2, build_zero, tabY_colsum k]
    split_ifs <;> omega
  · obtain ⟨i, u, hi⟩ := Plane.fourier_ray_cases hq hz x hx
    subst hi
    obtain ⟨a, b, c⟩ := tabPM_aux (jidx i) k
    unfold Ufac
    rw [build2_ray hq hz, build_ray hq hz]
    rcases eta_pm u with h | h
    · rw [h, if_pos rfl]
      linear_combination ((-1 : ℤ) ^ ((i : ℕ) / 4)) * a
    · rw [h, if_neg (by norm_num)]
      linear_combination ((-1 : ℤ) ^ ((i : ℕ) / 4)) * b

theorem Ufac_zero (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : Plane.IsGen z)
    (k : Fin 4) : Ufac z 0 k = if k = 0 then 1 else 0 := by
  have h := two_Ufac hq hz 0 k
  rw [build_zero, tabY_colsum k] at h
  split_ifs at h ⊢ <;> omega

theorem sum_build (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z)
    (H Z : Fin 4 → Fin 4 → ℤ) (k : Fin 4) :
    ∑ y, build z H Z y k = (Fintype.card F : ℤ) * ∑ j, H j k := by
  obtain ⟨ψ, hψ⟩ := Plane.fourier_exists_primitive F
  have hdet : ∀ y : F × F, Plane.det y 0 = 0 := by
    intro y
    simp [Plane.det]
  have h := lemma5_fourier_zero_proof hq hz ψ hψ H Z k
  unfold fhat at h
  simp only [hdet, AddChar.map_zero_eq_one, mul_one] at h
  exact_mod_cast h

theorem eps_facts (n : ℕ) :
    (starRingEnd ℂ) ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n ∧ ((-1 : ℂ) ^ n) ^ 2 = 1 := by
  constructor
  · simp
  · rw [← pow_mul, mul_comm, pow_mul]
    norm_num

theorem pair_form {G ε η b t b' t' qq : ℂ} (hG : (starRingEnd ℂ) G = -G) (hG2 : G ^ 2 = -qq)
    (hqq : (starRingEnd ℂ) qq = qq) (hε : (starRingEnd ℂ) ε = ε) (hε2 : ε ^ 2 = 1)
    (hη : (starRingEnd ℂ) η = η) (hη2 : η ^ 2 = 1) (hb : (starRingEnd ℂ) b = b)
    (ht : (starRingEnd ℂ) t = t) :
    (starRingEnd ℂ) (ε * (qq * b - η * G * t)) * (ε * (qq * b' - η * G * t')) =
      qq ^ 2 * b * b' + qq * t * t' + qq * η * G * (t * b' - b * t') := by
  have e : (starRingEnd ℂ) (ε * (qq * b - η * G * t)) = ε * (qq * b + η * G * t) := by
    simp only [map_mul, map_sub, hG, hε, hqq, hη, hb, ht] <;> ring
  rw [e]
  linear_combination (qq ^ 2 * b * b' + qq * η * G * (t * b' - b * t') - η ^ 2 * G ^ 2 * t * t') * hε2
    - t * t' * G ^ 2 * hη2 - t * t' * hG2

theorem conj_gauss' (hq : Fintype.card F % 4 = 3) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) :
    (starRingEnd ℂ) (Plane.fourierGauss ψ) = - Plane.fourierGauss ψ :=
  conj_gauss hq ψ hψ

theorem fhat_pair (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z)
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (H Z : Fin 4 → Fin 4 → ℤ) (k k' : Fin 4)
    (i : Fin (Fintype.card F + 1)) (c : Fˣ) :
    (starRingEnd ℂ) (fhat ψ (build z H Z) k ((c : F) • Plane.gpow z i)) *
        fhat ψ (build z H Z) k' ((c : F) • Plane.gpow z i) =
      (Fintype.card F : ℂ) ^ 2 * (H (jidx i) k : ℂ) * (H (jidx i) k' : ℂ) +
        (Fintype.card F : ℂ) * (tz z Z (jidx i) k : ℂ) * (tz z Z (jidx i) k' : ℂ) +
        (Fintype.card F : ℂ) * (Plane.eta (c : F) : ℂ) * Plane.fourierGauss ψ *
          ((tz z Z (jidx i) k : ℂ) * (H (jidx i) k' : ℂ) -
            (H (jidx i) k : ℂ) * (tz z Z (jidx i) k' : ℂ)) := by
  have hq4 : Fintype.card F % 4 = 3 := by omega
  rw [lemma5_fourier_proof hq hz ψ hψ H Z k i c, lemma5_fourier_proof hq hz ψ hψ H Z k' i c]
  obtain ⟨he1, he2⟩ := eps_facts ((i : ℕ) / 4)
  have hη2 : ((Plane.eta (c : F) : ℤ) : ℂ) ^ 2 = 1 := by
    have h := eta_sq_one c
    have h' := congrArg (fun x : ℤ => (x : ℂ)) h
    push_cast at h'
    exact h'
  exact pair_form (conj_gauss' hq4 ψ hψ) (Plane.fourierGauss_sq hq4 ψ hψ)
    (map_natCast (starRingEnd ℂ) (Fintype.card F)) he1 he2 (map_intCast _ _) hη2
    (map_intCast _ _) (map_intCast _ _)

theorem build_corr (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z)
    (H Z : Fin 4 → Fin 4 → ℤ) (h0 : ∑ k : Fin 4, (∑ j, H j k) ^ 2 = 4)
    (hj : ∀ j : Fin 4, ∑ k : Fin 4,
      ((Fintype.card F : ℤ) * (H j k) ^ 2 + (tz z Z j k) ^ 2) = 4 * (Fintype.card F : ℤ))
    (s : F × F) :
    ∑ x, ∑ k : Fin 4, build z H Z x k * build z H Z (x + s) k =
      if s = 0 then 4 * (Fintype.card F : ℤ) ^ 2 else 0 := by
  obtain ⟨ψ, hψ⟩ := Plane.fourier_exists_primitive F
  have hq4 : Fintype.card F % 4 = 3 := by omega
  have hflat : ∀ d, ∑ k : Fin 4, (starRingEnd ℂ) (fhat ψ (build z H Z) k d) *
      fhat ψ (build z H Z) k d = ((4 * (Fintype.card F : ℤ) ^ 2 : ℤ) : ℂ) := by
    intro d
    by_cases hd : d = 0
    · subst hd
      have e : ∀ k : Fin 4, (starRingEnd ℂ) (fhat ψ (build z H Z) k 0) *
          fhat ψ (build z H Z) k 0 = (((Fintype.card F : ℤ) ^ 2 * (∑ j, H j k) ^ 2 : ℤ) : ℂ) := by
        intro k
        rw [lemma5_fourier_zero_proof hq hz ψ hψ H Z k, map_mul, map_natCast, map_intCast]
        push_cast
        ring
      have hsumZ : ∑ k : Fin 4, (Fintype.card F : ℤ) ^ 2 * (∑ j, H j k) ^ 2 =
          4 * (Fintype.card F : ℤ) ^ 2 := by
        rw [← Finset.mul_sum, h0]
        ring
      calc ∑ k : Fin 4, (starRingEnd ℂ) (fhat ψ (build z H Z) k 0) *
              fhat ψ (build z H Z) k 0
          = ∑ k : Fin 4, (((Fintype.card F : ℤ) ^ 2 * (∑ j, H j k) ^ 2 : ℤ) : ℂ) :=
            Finset.sum_congr rfl (fun k _ => e k)
        _ = ((∑ k : Fin 4, (Fintype.card F : ℤ) ^ 2 * (∑ j, H j k) ^ 2 : ℤ) : ℂ) := by
            push_cast
            try rfl
        _ = _ := by rw [hsumZ]
    · obtain ⟨i, c, hi⟩ := Plane.fourier_ray_cases hq4 hz d hd
      subst hi
      have e : ∀ k : Fin 4, (starRingEnd ℂ) (fhat ψ (build z H Z) k ((c : F) • Plane.gpow z i)) *
          fhat ψ (build z H Z) k ((c : F) • Plane.gpow z i) =
          (((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) * (H (jidx i) k) ^ 2 +
            (tz z Z (jidx i) k) ^ 2) : ℤ) : ℂ) := by
        intro k
        rw [fhat_pair hq hz ψ hψ H Z k k i c]
        push_cast
        ring
      have hsumZ : ∑ k : Fin 4, (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) * (H (jidx i) k) ^ 2 +
            (tz z Z (jidx i) k) ^ 2) = 4 * (Fintype.card F : ℤ) ^ 2 := by
        rw [← Finset.mul_sum, hj (jidx i)]
        ring
      calc ∑ k : Fin 4, (starRingEnd ℂ) (fhat ψ (build z H Z) k ((c : F) • Plane.gpow z i)) *
              fhat ψ (build z H Z) k ((c : F) • Plane.gpow z i)
          = ∑ k : Fin 4, (((Fintype.card F : ℤ) * ((Fintype.card F : ℤ) * (H (jidx i) k) ^ 2 +
            (tz z Z (jidx i) k) ^ 2) : ℤ) : ℂ) :=
            Finset.sum_congr rfl (fun k _ => e k)
        _ = ((∑ k : Fin 4, (Fintype.card F : ℤ) * ((Fintype.card F : ℤ) * (H (jidx i) k) ^ 2 +
            (tz z Z (jidx i) k) ^ 2) : ℤ) : ℂ) := by
            push_cast
            try rfl
        _ = _ := by rw [hsumZ]
  exact corr_of_flat hψ (build z H Z) (4 * (Fintype.card F : ℤ) ^ 2) hflat s

theorem build_right (hq : Fintype.card F % 8 = 3) {z : F × F} (hz : Plane.IsGen z)
    (H Z : Fin 4 → Fin 4 → ℤ)
    (hc : ∀ j : Fin 4, (tz z Z j 0 * H j 2 - H j 0 * tz z Z j 2) -
      (tz z Z j 1 * H j 3 - H j 1 * tz z Z j 3) = 0) :
    RightCondition (build z H Z) := by
  obtain ⟨ψ, hψ⟩ := Plane.fourier_exists_primitive F
  have hq4 : Fintype.card F % 4 = 3 := by omega
  refine right_of_im hψ _ (fun d => ?_)
  by_cases hd : d = 0
  · subst hd
    have e : (starRingEnd ℂ) (fhat ψ (build z H Z) 0 0) * fhat ψ (build z H Z) 2 0 -
        (starRingEnd ℂ) (fhat ψ (build z H Z) 1 0) * fhat ψ (build z H Z) 3 0 =
        (((Fintype.card F : ℤ) ^ 2 * ((∑ j, H j 0) * (∑ j, H j 2) -
          (∑ j, H j 1) * (∑ j, H j 3)) : ℤ) : ℂ) := by
      rw [lemma5_fourier_zero_proof hq hz ψ hψ H Z 0, lemma5_fourier_zero_proof hq hz ψ hψ H Z 1,
        lemma5_fourier_zero_proof hq hz ψ hψ H Z 2, lemma5_fourier_zero_proof hq hz ψ hψ H Z 3]
      simp only [map_mul, map_natCast, map_intCast]
      push_cast
      ring
    rw [e]
    first
      | exact Complex.intCast_im _
      | simp
  · obtain ⟨i, c, hi⟩ := Plane.fourier_ray_cases hq4 hz d hd
    subst hi
    have hM := congrArg (fun x : ℤ => (x : ℂ)) (hc (jidx i))
    push_cast at hM
    have e : (starRingEnd ℂ) (fhat ψ (build z H Z) 0 ((c : F) • Plane.gpow z i)) *
        fhat ψ (build z H Z) 2 ((c : F) • Plane.gpow z i) -
        (starRingEnd ℂ) (fhat ψ (build z H Z) 1 ((c : F) • Plane.gpow z i)) *
        fhat ψ (build z H Z) 3 ((c : F) • Plane.gpow z i) =
        ((((Fintype.card F : ℤ) ^ 2 * H (jidx i) 0 * H (jidx i) 2 +
          (Fintype.card F : ℤ) * tz z Z (jidx i) 0 * tz z Z (jidx i) 2) -
          ((Fintype.card F : ℤ) ^ 2 * H (jidx i) 1 * H (jidx i) 3 +
          (Fintype.card F : ℤ) * tz z Z (jidx i) 1 * tz z Z (jidx i) 3) : ℤ) : ℂ) := by
      rw [fhat_pair hq hz ψ hψ H Z 0 2 i c, fhat_pair hq hz ψ hψ H Z 1 3 i c]
      push_cast
      linear_combination ((Fintype.card F : ℂ) * (Plane.eta (c : F) : ℂ) *
        Plane.fourierGauss ψ) * hM
    rw [e]
    first
      | exact Complex.intCast_im _
      | simp

end Inputs

end RegProd
