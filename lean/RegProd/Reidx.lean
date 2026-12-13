import RegProd.Defs
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin

/-! Shared small lemmas: reindexing sums by a bijection, sign negation. -/

namespace RegProd

open Finset

/-- Reindex a sum over a finite group along a bijection given by an explicit inverse. -/
theorem sum_reidx {G : Type*} [Fintype G] (f g : G → G) (h1 : ∀ x, g (f x) = x)
    (h2 : ∀ x, f (g x) = x) (φ : G → ℤ) : ∑ w, φ (f w) = ∑ x, φ x :=
  Equiv.sum_comp (⟨f, g, h1, h2⟩ : G ≃ G) φ

theorem pm_neg {b : ℤ} (h : b = 1 ∨ b = -1) : -b = 1 ∨ -b = -1 := by omega

end RegProd
