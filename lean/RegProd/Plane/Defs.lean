import Mathlib

/-!
The plane F x F = F[i] and its determinant form.

Copied from the prime-power-squares formalization:
J. Kline, Hadamard matrices of order 2^s q^2 (prime-power squares), v0.2.0,
doi:10.5281/zenodo.25078834, file PPSq/Defs.lean (lines 33-67).
License of the source: GPL-3.0-only. Namespace renamed PPSq -> RegProd.Plane; imports adjusted;
parts about Q(zeta), quaternions, Hmat, sigma are omitted. Proofs are unchanged.
-/

noncomputable section

namespace RegProd.Plane

section Plane

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Multiplication in `F[i]`, `i^2 = -1`, on pairs `(a, b) = a + b i`. -/
def gmul (x y : F × F) : F × F :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- `gpow z r = z^r` in `F[i]`. -/
def gpow (z : F × F) : ℕ → F × F
  | 0 => (1, 0)
  | r + 1 => gmul (gpow z r) z

/-- The alternating form `det(x, y) = (x^q y - x y^q)/δ` with `δ = 2i`. -/
def det (x y : F × F) : F :=
  x.1 * y.2 - x.2 * y.1

/-- The quadratic character `η` of `F` (with `η 0 = 0`), as an integer. -/
def eta (t : F) : ℤ :=
  quadraticChar F t

/-- `z` generates the multiplicative group of `F[i]`. -/
def IsGen (z : F × F) : Prop :=
  ∀ x : F × F, x ≠ 0 → ∃ r : ℕ, gpow z r = x

/-- The matrix of `C` (Lemma 5) on the line representatives `z^r`, `0 ≤ r ≤ q`. -/
def Cmat (z : F × F) : Matrix (Fin (Fintype.card F + 1)) (Fin (Fintype.card F + 1)) ℤ :=
  fun r r' => eta (det (gpow z r) (gpow z r'))

open Classical in
/-- Some exponent `r` with `z^r = x` (and `0` if there is none, e.g. for `x = 0`). -/
def expo (z x : F × F) : ℕ :=
  if h : ∃ r, gpow z r = x then Nat.find h else 0

end Plane

end RegProd.Plane
