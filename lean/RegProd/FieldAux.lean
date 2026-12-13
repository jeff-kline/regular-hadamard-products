import Mathlib

/-! Existence of a finite field of prime-power order, as a type in `Type`. -/

namespace RegProd

theorem exists_field_of_primePow (p : ℕ) (hp : IsPrimePow p) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = p := by
  obtain ⟨ℓ, k, hℓ, hk, rfl⟩ := (isPrimePow_nat_iff p).mp hp
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  letI : Fintype (GaloisField ℓ k) := Fintype.ofFinite _
  refine ⟨GaloisField ℓ k, inferInstance, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card ℓ k hk.ne'

end RegProd
