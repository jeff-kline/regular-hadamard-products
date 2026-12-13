# R-01 report: definitions and statements (all proofs `sorry`)

Branch `lean`, CI: setup run 49112290161 (34568dc) passed (2m38s). R-01 run 49112573629, commit "R-01: definitions and statements", 2m22s, SUCCESS on the first push (1 of 6 runs used). Only warnings: `sorry` in the 10 pinned declarations, and Mathlib "module system" import warnings. Audit step `#print axioms` ran for all 10 names.

## Hypotheses added beyond the brief
- None added to make statements true at degenerate values. Checked mentally: t=1 (trivial V): prodF U A = A, so sign/sum/complementary statements hold; necessity correctly needs t>1 (at t=1 it is false in general). t=0 impossible (card V = 0 contradicts a group). Trivial G (r=1): A = (1,1,1,1), RightCondition holds trivially; gs gives H of order 4, sum 2.
- Unused-for-the-proof-but-kept hypotheses (harmless, mirror the paper): `hcard`, sums `hs`, `hA` in prodF_complementary_of_right and necessity. Possibly droppable later (my inference: the Fourier argument only uses complementarity of A and the structure of U).
- `prodF_sign_and_sum` takes any `r : ℤ`, needs no complementarity and no card hypothesis.
- Sums are over ℤ with ℕ casts; `regular_of_product` uses sum `2 * t * r` (casts of t, r : ℕ).

## Derivation of RightCondition (shift form)
(P_i)_{uv} = A_i(v-u). (P0 P2ᵀ)_{uw} = Σ_v A0(v-u) A2(v-w); substitute x = v-u, s = u-w: = Σ_x A0(x) A2(x+s) =: C02(s). Same for 1,3. D(s) := C02(s) - C13(s) is the (u,w) entry with s=u-w; the (w,u) entry is D(-s) = Σ_x (A0(x)A2(x-s) - A1(x)A3(x-s)) (by relabeling, Σ_x A0(x)A2(x+(-s))). Symmetry of P0P2ᵀ - P1P3ᵀ is D(s)=D(-s) for all s, which is exactly `RightCondition`. Not verified against the Fourier form (right) d02 = d13; I took the matrix statement as directed.

## Ambiguities in the paper
- "Concentrated" in the Introduction does not say the U_i supports partition V as a hypothesis (stated as a consequence); I did not include it. It follows from signed-coordinate values.
- Sum `k·1` in Lemma 3 / Prop 4 means every coordinate sum equals k (formalized that way).
- Prop 4 conjugation: `conj(w(-x))` uses the group inverse on V (formalized as `-x`). F3 = -Im q since F1 - iF3 = q.
- Prop 4 proof uses only Fourier energies; whether `A` sign/sum hypotheses are needed for sufficiency is not clear from the text.

## Code (verbatim from the files; see lean/RegProd/*.lean)

### lean/RegProd/Defs.lean
```lean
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
```

### lean/RegProd/Statements.lean
```lean
namespace RegProd

open Finset

/-- Lemma 3 (label gs). -/
theorem gs_regular {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : ℕ) (hk : Fintype.card G = k ^ 2) (F : G → Fin 4 → ℤ)
    (hF : IsSign F) (hc : IsComplementary F) (hs : ∀ i, ∑ x : G, F x i = (k : ℤ)) :
    ∃ H : Matrix (Fin 4 × G) (Fin 4 × G) ℤ, IsRegularHadamard H (2 * (k : ℤ)) := by
  sorry

/-- Proposition 4, sign and sum part. -/
theorem prodF_sign_and_sum {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t : ℕ) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hA : IsSign A) (r : ℤ) (hs : ∀ i, ∑ u : G, A u i = r) :
    IsSign (prodF U A) ∧ ∀ i, ∑ xu : V × G, prodF U A xu i = (t : ℤ) * r := by
  sorry

/-- Proposition 4, sufficiency. -/
theorem prodF_complementary_of_right {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t r : ℕ) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hA : IsSign A) (hcard : Fintype.card G = r ^ 2)
    (hc : IsComplementary A) (hs : ∀ i, ∑ u : G, A u i = (r : ℤ))
    (hR : RightCondition A) :
    IsComplementary (prodF U A) := by
  sorry

/-- Proposition 4, necessity (`t` odd, `t > 1`). -/
theorem right_of_prodF_complementary {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t r : ℕ) (ht : Odd t) (ht1 : 1 < t) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hA : IsSign A) (hcard : Fintype.card G = r ^ 2)
    (hc : IsComplementary A) (hs : ∀ i, ∑ u : G, A u i = (r : ℤ))
    (hP : IsComplementary (prodF U A)) :
    RightCondition A := by
  sorry

end RegProd
```

### lean/RegProd/Theorems.lean
```lean
namespace RegProd

open Finset

/-- Product theorem: a concentrated system at `t` and a right input at `r` give a
regular Hadamard matrix of order `4 (t r)²` with common sum `2 t r`. -/
theorem regular_of_product {V G : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (t r : ℕ) (U : V → Fin 4 → ℤ) (hU : IsConcentrated t U)
    (A : G → Fin 4 → ℤ) (hA : IsSign A) (hcard : Fintype.card G = r ^ 2)
    (hc : IsComplementary A) (hs : ∀ i, ∑ u : G, A u i = (r : ℤ))
    (hR : RightCondition A) :
    ∃ H : Matrix (Fin 4 × (V × G)) (Fin 4 × (V × G)) ℤ,
      IsRegularHadamard H (2 * (t : ℤ) * (r : ℤ)) := by
  sorry

end RegProd
```

### lean/RegProd/Instance3.lean
```lean
namespace RegProd

open Finset

/-- Rows indexed by `x`, columns by `y`, entry the length-4 vector. -/
def U3tab : Fin 3 → Fin 3 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1]],
    ![![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0]],
    ![![0, 0, -1, 0], ![1, 0, 0, 0], ![0, 0, 0, -1]]]

def A3tab : Fin 3 → Fin 3 → Fin 4 → ℤ :=
  ![![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, -1, -1]],
    ![![1, 1, 1, -1], ![1, 1, 1, 1], ![-1, -1, -1, 1]],
    ![![1, 1, 1, 1], ![-1, -1, 1, 1], ![-1, 1, 1, 1]]]

def U3 : ZMod 3 × ZMod 3 → Fin 4 → ℤ := fun p => U3tab p.1 p.2
def A3 : ZMod 3 × ZMod 3 → Fin 4 → ℤ := fun p => A3tab p.1 p.2

theorem U3_concentrated : IsConcentrated 3 U3 := by
  sorry

theorem A3_sign : IsSign A3 := by
  sorry

theorem A3_complementary : IsComplementary A3 := by
  sorry

theorem A3_sums : ∀ i, ∑ u : ZMod 3 × ZMod 3, A3 u i = (3 : ℤ) := by
  sorry

theorem A3_right : RightCondition A3 := by
  sorry

end RegProd
```

### lean/RegProdAudit.lean
```lean
import RegProd

#print axioms RegProd.gs_regular
#print axioms RegProd.prodF_sign_and_sum
#print axioms RegProd.prodF_complementary_of_right
#print axioms RegProd.right_of_prodF_complementary
#print axioms RegProd.regular_of_product
#print axioms RegProd.U3_concentrated
#print axioms RegProd.A3_sign
#print axioms RegProd.A3_complementary
#print axioms RegProd.A3_sums
#print axioms RegProd.A3_right
```
