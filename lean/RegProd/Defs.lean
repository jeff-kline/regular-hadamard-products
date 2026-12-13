import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.Basic

/-! Definitions for the regular-Hadamard-products formalization.
All group-indexed objects are over a finite additive commutative group. -/

namespace RegProd

open Finset

/-- All values are `±1`. A "sign quadruple" is `F : G → Fin 4 → ℤ` with `IsSign F`. -/
def IsSign {G : Type*} (F : G → Fin 4 → ℤ) : Prop :=
  ∀ x i, F x i = 1 ∨ F x i = -1

section Groups

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Complementary (paper, Section 2): `∑_x F(x)ᵀ F(x+s) = 4|G| 1_{0}(s)`. -/
def IsComplementary (F : G → Fin 4 → ℤ) : Prop :=
  ∀ s : G, ∑ x : G, ∑ i : Fin 4, F x i * F (x + s) i =
    if s = 0 then 4 * (Fintype.card G : ℤ) else 0

/-- A signed coordinate vector in `ℤ⁴`: exactly one entry is `±1`, the others are `0`. -/
def IsSignedCoord (v : Fin 4 → ℤ) : Prop :=
  ∃ i : Fin 4, (v i = 1 ∨ v i = -1) ∧ ∀ j, j ≠ i → v j = 0

/-- Concentrated system of `T`-matrices at `t` (paper, Introduction):
`|V| = t²`, values signed coordinate vectors, `∑ U = t e₀`,
`∑_x U(x)ᵀ U(x+y) = t² 1_{0}(y)`. -/
def IsConcentrated (t : ℕ) (U : G → Fin 4 → ℤ) : Prop :=
  (∀ x, IsSignedCoord (U x)) ∧
  Fintype.card G = t ^ 2 ∧
  ∑ x : G, U x = (t : ℤ) • (Pi.single 0 1 : Fin 4 → ℤ) ∧
  ∀ y : G, ∑ x : G, ∑ i : Fin 4, U x i * U (x + y) i =
    if y = 0 then (t : ℤ) ^ 2 else 0

/-- Condition (right) in matrix form, shift form.
With `(P_i)_{uv} = A_i(v-u)`: `(P₀P₂ᵀ)_{uw} = ∑_v A₀(v-u) A₂(v-w) = C₀₂(u-w)` where
`C₀₂(s) = ∑_x A₀(x) A₂(x+s)`. So `P₀P₂ᵀ - P₁P₃ᵀ` is symmetric iff
`C(s) = C(-s)` for `C(s) = ∑_x (A₀(x)A₂(x+s) - A₁(x)A₃(x+s))`. -/
def RightCondition (A : G → Fin 4 → ℤ) : Prop :=
  ∀ s : G, ∑ x : G, (A x 0 * A (x + s) 2 - A x 1 * A (x + s) 3) =
    ∑ x : G, (A x 0 * A (x - s) 2 - A x 1 * A (x - s) 3)

end Groups

/-- Regular Hadamard matrix with common row and column sum `s`. -/
def IsRegularHadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℤ) (s : ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  H * H.transpose = (Fintype.card ι : ℤ) • (1 : Matrix ι ι ℤ) ∧
  (∀ i, ∑ j, H i j = s) ∧
  (∀ j, ∑ i, H i j = s)

/-- Complex conjugation on `ℤ[i]`. -/
def gconj (a : GaussianInt) : GaussianInt := ⟨a.re, -a.im⟩

section Product

variable {V G : Type*} [Neg V]

/-- Paper, Proposition 4. With `z = U₀ + iU₁`, `w = U₂ + iU₃`, `f = A₀ + iA₂`,
`g = A₁ - iA₃`:
`F₀ + iF₂ = z(x) f(u) + w(x) g(u)`,
`F₁ - iF₃ = -conj(w(-x)) f(u) + conj(z(-x)) g(u)`. -/
def prodF (U : V → Fin 4 → ℤ) (A : G → Fin 4 → ℤ) : V × G → Fin 4 → ℤ :=
  fun xu =>
    let z : V → GaussianInt := fun x => ⟨U x 0, U x 1⟩
    let w : V → GaussianInt := fun x => ⟨U x 2, U x 3⟩
    let f : G → GaussianInt := fun u => ⟨A u 0, A u 2⟩
    let g : G → GaussianInt := fun u => ⟨A u 1, -A u 3⟩
    let p : GaussianInt := z xu.1 * f xu.2 + w xu.1 * g xu.2
    let q : GaussianInt := -(gconj (w (-xu.1))) * f xu.2 + gconj (z (-xu.1)) * g xu.2
    -- F₀ = Re p, F₁ = Re q, F₂ = Im p, F₃ = -Im q  (since F₁ - iF₃ = q)
    ![p.re, q.re, p.im, -q.im]

end Product

end RegProd
