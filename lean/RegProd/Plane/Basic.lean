import RegProd.Plane.Defs

/-!
Plane powers: generator, line representatives, norm.

Copied from the prime-power-squares formalization:
J. Kline, Hadamard matrices of order 2^s q^2 (prime-power squares), v0.2.0,
doi:10.5281/zenodo.25078834, file PPSq/Plane.lean, file PPSq/PlanePowers.lean.
License of the source: GPL-3.0-only. Namespace renamed PPSq -> RegProd.Plane; imports adjusted;
parts about Q(zeta), quaternions, Hmat, sigma are omitted. Proofs are unchanged.
-/

noncomputable section

namespace RegProd.Plane

section P0


abbrev GaussianPlane (F : Type*) [Field F] := QuadraticAlgebra F (-1) 0

variable {F : Type*} [Field F]

/-- The coordinates used in the statement, viewed in the quadratic algebra. -/
def toPlane (x : F × F) : GaussianPlane F := ⟨x.1, x.2⟩

theorem toPlane_injective : Function.Injective (toPlane (F := F)) :=
  (QuadraticAlgebra.equivProd (-1 : F) 0).symm.injective

@[simp] theorem toPlane_zero : toPlane (0 : F × F) = 0 := rfl

theorem toPlane_gmul (x y : F × F) :
    toPlane (gmul x y) = toPlane x * toPlane y := by
  apply QuadraticAlgebra.ext <;> simp [toPlane, gmul] <;> ring

theorem toPlane_gpow (z : F × F) (r : ℕ) :
    toPlane (gpow z r) = toPlane z ^ r := by
  induction r with
  | zero => rw [pow_zero]; rfl
  | succ r ih => rw [gpow, toPlane_gmul, ih, pow_succ]

instance [Fintype F] : Fintype (GaussianPlane F) :=
  Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd (-1 : F) 0).symm

variable [Fintype F]

theorem plane_nonsquare (hq : Fintype.card F % 4 = 3) : ¬ IsSquare (-1 : F) :=
  fun h => FiniteField.isSquare_neg_one_iff.mp h hq

theorem exists_isGen_plane (hq : Fintype.card F % 4 = 3) : ∃ z : F × F, IsGen z := by
  letI : Fact (¬ IsSquare (-1 : F)) := ⟨plane_nonsquare hq⟩
  obtain ⟨u, hu⟩ := IsCyclic.exists_monoid_generator (α := (GaussianPlane F)ˣ)
  refine ⟨((u : GaussianPlane F).re, (u : GaussianPlane F).im), ?_⟩
  intro x hx
  have hx' : toPlane x ≠ 0 :=
    fun h => hx (toPlane_injective (h.trans toPlane_zero.symm))
  obtain ⟨r, hr⟩ := (Submonoid.mem_powers_iff _ _).mp (hu (Units.mk0 (toPlane x) hx'))
  refine ⟨r, toPlane_injective ?_⟩
  rw [toPlane_gpow]
  change (u : GaussianPlane F) ^ r = toPlane x
  simpa only [Units.val_pow_eq_pow_val, Units.val_mk0] using
    congrArg (fun v : (GaussianPlane F)ˣ => (v : GaussianPlane F)) hr

/-- Frobenius fixes the ground field and sends the quadratic generator to its negative. -/
private theorem plane_frobenius (hq : Fintype.card F % 4 = 3) (x : GaussianPlane F) :
    x ^ Fintype.card F = star x := by
  let i : GaussianPlane F := QuadraticAlgebra.omega
  have h₂ : i ^ 2 = -1 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have h₄ : i ^ 4 = 1 := by
    calc i ^ 4 = (i ^ 2) ^ 2 := by rw [← pow_mul]
         _ = 1 := by rw [h₂]; norm_num
  have h₃ : i ^ 3 = -i := by rw [pow_succ, h₂, neg_one_mul]
  have hi : star i = -i := by
    apply QuadraticAlgebra.ext <;> simp [i]
  have hΦ : FiniteField.frobeniusAlgHom F (GaussianPlane F) =
      (QuadraticAlgebra.starAlgEquiv (R := F) (a := -1) (b := 0)).toAlgHom := by
    apply QuadraticAlgebra.algHom_ext
    change i ^ Fintype.card F = star i
    have hcard : Fintype.card F = 4 * (Fintype.card F / 4) + 3 := by omega
    rw [hcard, pow_add, pow_mul, h₄, one_pow, one_mul, h₃, hi]
  exact DFunLike.congr_fun hΦ x

theorem gpow_norm_plane (hq : Fintype.card F % 4 = 3) (z : F × F) :
    gpow z (Fintype.card F + 1) = (z.1 ^ 2 + z.2 ^ 2, 0) := by
  apply toPlane_injective
  rw [toPlane_gpow, pow_succ, plane_frobenius hq]
  apply QuadraticAlgebra.ext
  · change (z.1 + 0 * z.2) * z.1 + (-1) * (-z.2) * z.2 = z.1 ^ 2 + z.2 ^ 2
    ring
  · change (z.1 + 0 * z.2) * z.2 + (-z.2) * z.1 + 0 * (-z.2) * z.2 = 0
    ring




end P0

section PP
variable {F : Type*} [Field F]

theorem gpow_add_scalar_period {z : F × F} {c : F} {m : ℕ}
    (h : gpow z m = (c, 0)) (r : ℕ) : gpow z (m + r) = c • gpow z r := by
  induction r with
  | zero => simpa [gpow, Prod.smul_mk, smul_eq_mul] using h
  | succ r ih =>
    change gmul (gpow z (m + r)) z = c • gmul (gpow z r) z
    rw [ih]
    apply Prod.ext
    · change (c * (gpow z r).1) * z.1 - (c * (gpow z r).2) * z.2 =
        c * ((gpow z r).1 * z.1 - (gpow z r).2 * z.2)
      ring
    · change (c * (gpow z r).1) * z.2 + (c * (gpow z r).2) * z.1 =
        c * ((gpow z r).1 * z.2 + (gpow z r).2 * z.1)
      ring

private theorem gpow_blocks {z : F × F} {c : F} {m : ℕ}
    (h : gpow z m = (c, 0)) (r k : ℕ) :
    gpow z (m * k + r) = c ^ k • gpow z r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, show m * k + m + r = m + (m * k + r) by ac_rfl,
      gpow_add_scalar_period h, ih, smul_smul, pow_succ']

variable [Fintype F] [DecidableEq F]

private theorem rayExpansion {z : F × F} {c : F} (hz : IsGen z)
    (h : gpow z (Fintype.card F + 1) = (c, 0)) (x : F × F) (hx : x ≠ 0) :
    ∃ (r : Fin (Fintype.card F + 1)) (k : ℕ),
      c ^ k ≠ 0 ∧ c ^ k • gpow z r = x := by
  obtain ⟨n, hn⟩ := hz x hx
  let m := Fintype.card F + 1
  let r : Fin m := ⟨n % m, Nat.mod_lt _ (Nat.succ_pos _)⟩
  let k := n / m
  have he : c ^ k • gpow z r = x := calc
    c ^ k • gpow z r = gpow z (m * (n / m) + n % m) :=
      (gpow_blocks h (n % m) k).symm
    _ = gpow z n := by rw [Nat.div_add_mod]
    _ = x := hn
  exact ⟨r, k, fun hk => hx (by simpa only [hk, zero_smul] using he.symm), he⟩

/-- The extra input `none` accounts for the origin in the cardinality comparison. -/
private def rayPoint (z : F × F) : Option (Fin (Fintype.card F + 1) × Fˣ) → F × F
  | none => 0
  | some (r, u) => (u : F) • gpow z r

private theorem rayPoint_injective {z : F × F} {c : F} (hz : IsGen z)
    (h : gpow z (Fintype.card F + 1) = (c, 0)) : Function.Injective (rayPoint z) := by
  refine ((Fintype.bijective_iff_surjective_and_card (rayPoint z)).2 ?_).1
  constructor
  · intro x
    by_cases hx : x = 0
    · exact ⟨none, hx.symm⟩
    obtain ⟨r, k, hck, he⟩ := rayExpansion hz h x hx
    exact ⟨some (r, Units.mk0 (c ^ k) hck), he⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    rw [Fintype.card_eq_card_units_add_one F]
    ring

private theorem rayCoordinates_unique {z : F × F} (hinj : Function.Injective (rayPoint z))
    {i j : Fin (Fintype.card F + 1)} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : a • gpow z i = b • gpow z j) : i = j ∧ a = b := by
  let u := Units.mk0 a ha
  let v := Units.mk0 b hb
  have hp : some (i, u) = some (j, v) := hinj he
  have hp' := Option.some.inj hp
  exact ⟨congrArg Prod.fst hp', congrArg (fun p : Fin (Fintype.card F + 1) × Fˣ => (p.2 : F)) hp'⟩

theorem gpow_lines_plane (hq : Fintype.card F % 4 = 3) {z : F × F} (hz : IsGen z)
    (x : F × F) (hx : x ≠ 0) :
    ∃! r : Fin (Fintype.card F + 1), ∃ c : F, c ≠ 0 ∧ x = c • gpow z r := by
  have h := gpow_norm_plane hq z
  obtain ⟨r, k, hck, he⟩ := rayExpansion hz h x hx
  refine ⟨r, ⟨_, hck, he.symm⟩, ?_⟩
  rintro j ⟨b, hb, hj⟩
  exact (rayCoordinates_unique (rayPoint_injective hz h) (i := j) (j := r) hb hck
    (hj.symm.trans he.symm)).1

theorem gpow_card_add_one_plane (hq : Fintype.card F % 4 = 3) {z : F × F}
    (hz : IsGen z) :
    ∃ c : F, eta c = -1 ∧ (∀ t : F, t ≠ 0 → ∃ k : ℕ, c ^ k = t) ∧
      gpow z (Fintype.card F + 1) = (c, 0) := by
  let c := z.1 ^ 2 + z.2 ^ 2
  have h : gpow z (Fintype.card F + 1) = (c, 0) := gpow_norm_plane hq z
  have hgen : ∀ t : F, t ≠ 0 → ∃ k : ℕ, c ^ k = t := by
    intro t ht
    have hpair : (t, (0 : F)) ≠ 0 := fun e => ht (congrArg Prod.fst e)
    obtain ⟨r, k, hck, he⟩ := rayExpansion hz h (t, 0) hpair
    have hzero : t • gpow z 0 = (t, 0) := by simp [gpow, Prod.smul_mk, smul_eq_mul]
    exact ⟨k, (rayCoordinates_unique (rayPoint_injective hz h) (i := r) (j := 0)
      hck ht (he.trans hzero.symm)).2⟩
  refine ⟨c, ?_, hgen, h⟩
  apply quadraticChar_neg_one_iff_not_isSquare.mpr
  intro hc
  obtain ⟨k, hk⟩ := hgen (-1) (by simp)
  apply plane_nonsquare hq
  simpa only [hk] using IsSquare.pow k hc


end PP

end RegProd.Plane
