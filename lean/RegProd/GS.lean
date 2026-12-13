import RegProd.Reidx

/-! Lemma 3 (Goethals-Seidel array), entrywise. -/

namespace RegProd

open Finset

section GS

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ### Reindexing lemmas -/

theorem sumD (F : G → Fin 4 → ℤ) (i : Fin 4) (u : G) : ∑ w, F (w - u) i = ∑ x, F x i :=
  sum_reidx (fun w => w - u) (fun x => x + u) (fun x => by show x - u + u = x; abel)
    (fun x => by show x + u - u = x; abel) (fun x => F x i)

theorem sumS (F : G → Fin 4 → ℤ) (i : Fin 4) (u : G) : ∑ w, F (-u - w) i = ∑ x, F x i :=
  sum_reidx (fun w => -u - w) (fun x => -u - x) (fun x => by show -u - (-u - x) = x; abel)
    (fun x => by show -u - (-u - x) = x; abel) (fun x => F x i)

theorem sumT (F : G → Fin 4 → ℤ) (i : Fin 4) (u : G) : ∑ w, F (u + w) i = ∑ x, F x i :=
  sum_reidx (fun w => u + w) (fun x => x - u) (fun x => by show u + x - u = x; abel)
    (fun x => by show u + (x - u) = x; abel) (fun x => F x i)

theorem csD (F : G → Fin 4 → ℤ) (i : Fin 4) (w : G) : ∑ u, F (w - u) i = ∑ x, F x i :=
  sum_reidx (fun u => w - u) (fun x => w - x) (fun x => by show w - (w - x) = x; abel)
    (fun x => by show w - (w - x) = x; abel) (fun x => F x i)

theorem csS (F : G → Fin 4 → ℤ) (i : Fin 4) (w : G) : ∑ u, F (-u - w) i = ∑ x, F x i :=
  sum_reidx (fun u => -u - w) (fun x => -x - w) (fun x => by show -(-x - w) - w = x; abel)
    (fun x => by show -(-x - w) - w = x; abel) (fun x => F x i)

theorem csT (F : G → Fin 4 → ℤ) (i : Fin 4) (w : G) : ∑ u, F (u + w) i = ∑ x, F x i :=
  sum_reidx (fun u => u + w) (fun x => x - w) (fun x => by show x + w - w = x; abel)
    (fun x => by show x - w + w = x; abel) (fun x => F x i)

/-! ### Correlations -/

def corrF (F : G → Fin 4 → ℤ) (i : Fin 4) (s : G) : ℤ := ∑ x, F x i * F (x + s) i

def Csum (F : G → Fin 4 → ℤ) (s : G) : ℤ :=
  corrF F 0 s + corrF F 1 s + corrF F 2 s + corrF F 3 s

theorem lemA (F : G → Fin 4 → ℤ) (i : Fin 4) (u u' : G) :
    ∑ w, F (w - u) i * F (w - u') i = corrF F i (u - u') := by
  unfold corrF
  refine Eq.trans ?_ (sum_reidx (fun w : G => w - u) (fun x => x + u)
    (fun x => by show x - u + u = x; abel) (fun x => by show x + u - u = x; abel)
    (fun x => F x i * F (x + (u - u')) i))
  apply Finset.sum_congr rfl
  intro w _
  show F (w - u) i * F (w - u') i = F (w - u) i * F (w - u + (u - u')) i
  have e : w - u + (u - u') = w - u' := by abel
  rw [e]

theorem lemB (F : G → Fin 4 → ℤ) (i : Fin 4) (u u' : G) :
    ∑ w, F (-u - w) i * F (-u' - w) i = corrF F i (u - u') := by
  unfold corrF
  refine Eq.trans ?_ (sum_reidx (fun w : G => -u - w) (fun x => -u - x)
    (fun x => by show -u - (-u - x) = x; abel) (fun x => by show -u - (-u - x) = x; abel)
    (fun x => F x i * F (x + (u - u')) i))
  apply Finset.sum_congr rfl
  intro w _
  show F (-u - w) i * F (-u' - w) i = F (-u - w) i * F (-u - w + (u - u')) i
  have e : -u - w + (u - u') = -u' - w := by abel
  rw [e]

theorem lemC (F : G → Fin 4 → ℤ) (i : Fin 4) (u u' : G) :
    ∑ w, F (u + w) i * F (u' + w) i = corrF F i (u - u') := by
  unfold corrF
  refine Eq.trans ?_ (sum_reidx (fun w : G => u' + w) (fun x => x - u')
    (fun x => by show u' + x - u' = x; abel) (fun x => by show u' + (x - u') = x; abel)
    (fun x => F x i * F (x + (u - u')) i))
  apply Finset.sum_congr rfl
  intro w _
  show F (u + w) i * F (u' + w) i = F (u' + w) i * F (u' + w + (u - u')) i
  have e : u' + w + (u - u') = u + w := by abel
  rw [e]
  ring

theorem Csum_eq [DecidableEq G] (F : G → Fin 4 → ℤ) (hc : IsComplementary F) (s : G) :
    Csum F s = if s = 0 then 4 * (Fintype.card G : ℤ) else 0 := by
  have h := hc s
  simp only [Fin.sum_univ_four, Finset.sum_add_distrib] at h
  exact h

/-! ### Cancellation lemmas for the off-diagonal blocks -/

theorem lemα (F : G → Fin 4 → ℤ) (a b : Fin 4) (u u' : G) :
    ∑ w, F (w - u) a * F (-u' - w) b = ∑ w, F (-u - w) b * F (w - u') a := by
  refine Eq.trans ?_ (sum_reidx (fun w : G => w + (u' - u)) (fun x => x - (u' - u))
    (fun x => by show x + (u' - u) - (u' - u) = x; abel)
    (fun x => by show x - (u' - u) + (u' - u) = x; abel)
    (fun x => F (-u - x) b * F (x - u') a))
  apply Finset.sum_congr rfl
  intro w _
  show F (w - u) a * F (-u' - w) b = F (-u - (w + (u' - u))) b * F (w + (u' - u) - u') a
  have e1 : -u - (w + (u' - u)) = -u' - w := by abel
  have e2 : w + (u' - u) - u' = w - u := by abel
  rw [e1, e2]
  ring

theorem lemβ (F : G → Fin 4 → ℤ) (a b : Fin 4) (u u' : G) :
    ∑ w, F (-u - w) a * F (u' + w) b = ∑ w, F (-u - w) b * F (u' + w) a := by
  refine Eq.trans ?_ (sum_reidx (fun w : G => -u - u' - w) (fun x => -u - u' - x)
    (fun x => by show -u - u' - (-u - u' - x) = x; abel)
    (fun x => by show -u - u' - (-u - u' - x) = x; abel)
    (fun x => F (-u - x) b * F (u' + x) a))
  apply Finset.sum_congr rfl
  intro w _
  show F (-u - w) a * F (u' + w) b = F (-u - (-u - u' - w)) b * F (u' + (-u - u' - w)) a
  have e1 : -u - (-u - u' - w) = u' + w := by abel
  have e2 : u' + (-u - u' - w) = -u - w := by abel
  rw [e1, e2]
  ring

theorem lemγ (F : G → Fin 4 → ℤ) (a b : Fin 4) (u u' : G) :
    ∑ w, F (w - u) a * F (u' + w) b = ∑ w, F (u + w) b * F (w - u') a := by
  refine Eq.trans ?_ (sum_reidx (fun w : G => w - (u - u')) (fun x => x + (u - u'))
    (fun x => by show x - (u - u') + (u - u') = x; abel)
    (fun x => by show x + (u - u') - (u - u') = x; abel)
    (fun x => F (u + x) b * F (x - u') a))
  apply Finset.sum_congr rfl
  intro w _
  show F (w - u) a * F (u' + w) b = F (u + (w - (u - u'))) b * F (w - (u - u') - u') a
  have e1 : u + (w - (u - u')) = u' + w := by abel
  have e2 : w - (u - u') - u' = w - u := by abel
  rw [e1, e2]
  ring

theorem lemδ (F : G → Fin 4 → ℤ) (a b : Fin 4) (u u' : G) :
    ∑ w, F (-u - w) a * F (-u' - w) b = ∑ w, F (u + w) b * F (u' + w) a := by
  refine Eq.trans ?_ (sum_reidx (fun w : G => -u - u' - w) (fun x => -u - u' - x)
    (fun x => by show -u - u' - (-u - u' - x) = x; abel)
    (fun x => by show -u - u' - (-u - u' - x) = x; abel)
    (fun x => F (u + x) b * F (u' + x) a))
  apply Finset.sum_congr rfl
  intro w _
  show F (-u - w) a * F (-u' - w) b = F (u + (-u - u' - w)) b * F (u' + (-u - u' - w)) a
  have e1 : u + (-u - u' - w) = -u' - w := by abel
  have e2 : u' + (-u - u' - w) = -u - w := by abel
  rw [e1, e2]
  ring

/-! ### The array -/

/-- Block `(p, q)` of the Goethals-Seidel array (first block column negated),
entry `(u, w)`. -/
def blk (F : G → Fin 4 → ℤ) (p q : Fin 4) (u w : G) : ℤ :=
  match p.val, q.val with
  | 0, 0 => -F (w - u) 0
  | 0, 1 => F (-u - w) 1
  | 0, 2 => F (-u - w) 2
  | 0, 3 => F (-u - w) 3
  | 1, 0 => F (-u - w) 1
  | 1, 1 => F (w - u) 0
  | 1, 2 => -F (u + w) 3
  | 1, 3 => F (u + w) 2
  | 2, 0 => F (-u - w) 2
  | 2, 1 => F (u + w) 3
  | 2, 2 => F (w - u) 0
  | 2, 3 => -F (u + w) 1
  | 3, 0 => F (-u - w) 3
  | 3, 1 => -F (u + w) 2
  | 3, 2 => F (u + w) 1
  | _, _ => F (w - u) 0

variable (F : G → Fin 4 → ℤ) (u u' w : G)

theorem blk00 : blk F 0 0 u w = -F (w - u) 0 := rfl
theorem blk01 : blk F 0 1 u w = F (-u - w) 1 := rfl
theorem blk02 : blk F 0 2 u w = F (-u - w) 2 := rfl
theorem blk03 : blk F 0 3 u w = F (-u - w) 3 := rfl
theorem blk10 : blk F 1 0 u w = F (-u - w) 1 := rfl
theorem blk11 : blk F 1 1 u w = F (w - u) 0 := rfl
theorem blk12 : blk F 1 2 u w = -F (u + w) 3 := rfl
theorem blk13 : blk F 1 3 u w = F (u + w) 2 := rfl
theorem blk20 : blk F 2 0 u w = F (-u - w) 2 := rfl
theorem blk21 : blk F 2 1 u w = F (u + w) 3 := rfl
theorem blk22 : blk F 2 2 u w = F (w - u) 0 := rfl
theorem blk23 : blk F 2 3 u w = -F (u + w) 1 := rfl
theorem blk30 : blk F 3 0 u w = F (-u - w) 3 := rfl
theorem blk31 : blk F 3 1 u w = -F (u + w) 2 := rfl
theorem blk32 : blk F 3 2 u w = F (u + w) 1 := rfl
theorem blk33 : blk F 3 3 u w = F (w - u) 0 := rfl

/-- The `4|G| x 4|G|` matrix. -/
def GSmat : Matrix (Fin 4 × G) (Fin 4 × G) ℤ := Matrix.of fun a b => blk F a.1 b.1 a.2 b.2

/-- Gram block `(p, p')`, entry `(u, u')`. -/
def gram (p p' : Fin 4) (u u' : G) : ℤ := ∑ q : Fin 4, ∑ w : G, blk F p q u w * blk F p' q u' w

theorem gsmat_mul_apply (p p' : Fin 4) (u u' : G) :
    (GSmat F * (GSmat F).transpose) (p, u) (p', u') = gram F p p' u u' := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, GSmat,
    Fintype.sum_prod_type, gram]

theorem gram_comm (p p' : Fin 4) (u u' : G) : gram F p' p u' u = gram F p p' u u' := by
  unfold gram
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro w _
  ring

/-! ### Diagonal blocks -/

theorem gramD0 : gram F 0 0 u u' = Csum F (u - u') := by
  simp only [gram, Csum, Fin.sum_univ_four, blk00, blk01, blk02, blk03, neg_mul_neg,
    lemA, lemB, lemC] <;> ring

theorem gramD1 : gram F 1 1 u u' = Csum F (u - u') := by
  simp only [gram, Csum, Fin.sum_univ_four, blk10, blk11, blk12, blk13, neg_mul_neg,
    lemA, lemB, lemC] <;> ring

theorem gramD2 : gram F 2 2 u u' = Csum F (u - u') := by
  simp only [gram, Csum, Fin.sum_univ_four, blk20, blk21, blk22, blk23, neg_mul_neg,
    lemA, lemB, lemC] <;> ring

theorem gramD3 : gram F 3 3 u u' = Csum F (u - u') := by
  simp only [gram, Csum, Fin.sum_univ_four, blk30, blk31, blk32, blk33, neg_mul_neg,
    lemA, lemB, lemC] <;> ring

theorem gram_diag (p : Fin 4) : gram F p p u u' = Csum F (u - u') := by
  fin_cases p
  · exact gramD0 F u u'
  · exact gramD1 F u u'
  · exact gramD2 F u u'
  · exact gramD3 F u u'

/-! ### Off-diagonal blocks -/

theorem gram01 : gram F 0 1 u u' = 0 := by
  simp only [gram, Fin.sum_univ_four, blk00, blk01, blk02, blk03, blk10, blk11, blk12, blk13,
    neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  linarith [lemα F 0 1 u u', lemβ F 2 3 u u']

theorem gram02 : gram F 0 2 u u' = 0 := by
  simp only [gram, Fin.sum_univ_four, blk00, blk01, blk02, blk03, blk20, blk21, blk22, blk23,
    neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  linarith [lemα F 0 2 u u', lemβ F 1 3 u u']

theorem gram03 : gram F 0 3 u u' = 0 := by
  simp only [gram, Fin.sum_univ_four, blk00, blk01, blk02, blk03, blk30, blk31, blk32, blk33,
    neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  linarith [lemα F 0 3 u u', lemβ F 2 1 u u']

theorem gram12 : gram F 1 2 u u' = 0 := by
  simp only [gram, Fin.sum_univ_four, blk10, blk11, blk12, blk13, blk20, blk21, blk22, blk23,
    neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  linarith [lemδ F 1 2 u u', lemγ F 0 3 u u']

theorem gram13 : gram F 1 3 u u' = 0 := by
  simp only [gram, Fin.sum_univ_four, blk10, blk11, blk12, blk13, blk30, blk31, blk32, blk33,
    neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  linarith [lemδ F 1 3 u u', lemγ F 0 2 u u']

theorem gram23 : gram F 2 3 u u' = 0 := by
  simp only [gram, Fin.sum_univ_four, blk20, blk21, blk22, blk23, blk30, blk31, blk32, blk33,
    neg_mul, mul_neg, neg_neg, Finset.sum_neg_distrib]
  linarith [lemδ F 2 3 u u', lemγ F 0 1 u u']

theorem gram10 : gram F 1 0 u u' = 0 := (gram_comm F 0 1 u' u).trans (gram01 F u' u)
theorem gram20 : gram F 2 0 u u' = 0 := (gram_comm F 0 2 u' u).trans (gram02 F u' u)
theorem gram30 : gram F 3 0 u u' = 0 := (gram_comm F 0 3 u' u).trans (gram03 F u' u)
theorem gram21 : gram F 2 1 u u' = 0 := (gram_comm F 1 2 u' u).trans (gram12 F u' u)
theorem gram31 : gram F 3 1 u u' = 0 := (gram_comm F 1 3 u' u).trans (gram13 F u' u)
theorem gram32 : gram F 3 2 u u' = 0 := (gram_comm F 2 3 u' u).trans (gram23 F u' u)

theorem gram_off (p p' : Fin 4) (h : p ≠ p') : gram F p p' u u' = 0 := by
  fin_cases p <;> fin_cases p'
  · exact absurd rfl h
  · exact gram01 F u u'
  · exact gram02 F u u'
  · exact gram03 F u u'
  · exact gram10 F u u'
  · exact absurd rfl h
  · exact gram12 F u u'
  · exact gram13 F u u'
  · exact gram20 F u u'
  · exact gram21 F u u'
  · exact absurd rfl h
  · exact gram23 F u u'
  · exact gram30 F u u'
  · exact gram31 F u u'
  · exact gram32 F u u'
  · exact absurd rfl h

/-! ### Row and column sums -/

theorem rowsum {F : G → Fin 4 → ℤ} {k : ℕ} (hs : ∀ i, ∑ x, F x i = (k : ℤ)) (u : G) (p : Fin 4) :
    ∑ q : Fin 4, ∑ w : G, blk F p q u w = 2 * (k : ℤ) := by
  have r0 : ∑ q : Fin 4, ∑ w : G, blk F 0 q u w = 2 * (k : ℤ) := by
    simp only [Fin.sum_univ_four, blk00, blk01, blk02, blk03, Finset.sum_neg_distrib,
      sumD, sumS, sumT, hs]
    ring
  have r1 : ∑ q : Fin 4, ∑ w : G, blk F 1 q u w = 2 * (k : ℤ) := by
    simp only [Fin.sum_univ_four, blk10, blk11, blk12, blk13, Finset.sum_neg_distrib,
      sumD, sumS, sumT, hs]
    ring
  have r2 : ∑ q : Fin 4, ∑ w : G, blk F 2 q u w = 2 * (k : ℤ) := by
    simp only [Fin.sum_univ_four, blk20, blk21, blk22, blk23, Finset.sum_neg_distrib,
      sumD, sumS, sumT, hs]
    ring
  have r3 : ∑ q : Fin 4, ∑ w : G, blk F 3 q u w = 2 * (k : ℤ) := by
    simp only [Fin.sum_univ_four, blk30, blk31, blk32, blk33, Finset.sum_neg_distrib,
      sumD, sumS, sumT, hs]
    ring
  fin_cases p
  exacts [r0, r1, r2, r3]

theorem colsum {F : G → Fin 4 → ℤ} {k : ℕ} (hs : ∀ i, ∑ x, F x i = (k : ℤ)) (w : G) (q : Fin 4) :
    ∑ p : Fin 4, ∑ u : G, blk F p q u w = 2 * (k : ℤ) := by
  have c0 : ∑ p : Fin 4, ∑ u : G, blk F p 0 u w = 2 * (k : ℤ) := by
    simp only [Fin.sum_univ_four, blk00, blk10, blk20, blk30, Finset.sum_neg_distrib,
      csD, csS, csT, hs]
    ring
  have c1 : ∑ p : Fin 4, ∑ u : G, blk F p 1 u w = 2 * (k : ℤ) := by
    simp only [Fin.sum_univ_four, blk01, blk11, blk21, blk31, Finset.sum_neg_distrib,
      csD, csS, csT, hs]
    ring
  have c2 : ∑ p : Fin 4, ∑ u : G, blk F p 2 u w = 2 * (k : ℤ) := by
    simp only [Fin.sum_univ_four, blk02, blk12, blk22, blk32, Finset.sum_neg_distrib,
      csD, csS, csT, hs]
    ring
  have c3 : ∑ p : Fin 4, ∑ u : G, blk F p 3 u w = 2 * (k : ℤ) := by
    simp only [Fin.sum_univ_four, blk03, blk13, blk23, blk33, Finset.sum_neg_distrib,
      csD, csS, csT, hs]
    ring
  fin_cases q
  exacts [c0, c1, c2, c3]

/-! ### The theorem -/

theorem gs_main [DecidableEq G] (k : ℕ) (hk : Fintype.card G = k ^ 2) (F : G → Fin 4 → ℤ)
    (hF : IsSign F) (hc : IsComplementary F) (hs : ∀ i, ∑ x, F x i = (k : ℤ)) :
    IsRegularHadamard (GSmat F) (2 * (k : ℤ)) := by
  unfold IsRegularHadamard
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨p, u⟩ ⟨q, w⟩
    show blk F p q u w = 1 ∨ blk F p q u w = -1
    fin_cases p <;> fin_cases q <;> first | exact hF _ _ | exact pm_neg (hF _ _)
  · ext ⟨p, u⟩ ⟨p', u'⟩
    rw [gsmat_mul_apply]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hp : p = p'
    · rw [← hp]
      rw [gram_diag F u u' p, Csum_eq F hc (u - u')]
      by_cases hu : u = u'
      · rw [← hu]
        simp
      · have h' : u - u' ≠ 0 := sub_ne_zero.mpr hu
        simp [h', hu]
    · rw [gram_off F u u' p p' hp]
      simp [hp]
  · rintro ⟨p, u⟩
    show ∑ j : Fin 4 × G, blk F p j.1 u j.2 = 2 * (k : ℤ)
    rw [Fintype.sum_prod_type]
    exact rowsum hs u p
  · rintro ⟨q, w⟩
    show ∑ j : Fin 4 × G, blk F j.1 q j.2 w = 2 * (k : ℤ)
    rw [Fintype.sum_prod_type]
    exact colsum hs w q

end GS

end RegProd
