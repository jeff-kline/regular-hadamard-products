import RegProd.Defs
import RegProd.Plane.Basic
import RegProd.Plane.Fourier
import RegProd.Plane.LineSquare

/-! Tier B definitions: the build function of the paper (eq. (build), `h = 4`), the data tables
of Section 5, the factors `A` (right) and `U` (left), and the matrix `K` of Lemma 5.

Modelling: `F` is a finite field with `q = card F ≡ 3 (mod 8)`; the plane is `F × F`
(`RegProd.Plane`), `z` generates its multiplicative group, and `m = (q+1)/4`.
Every `x ≠ 0` is `z^r` for `r = expo z x`; writing `r = (q+1) n + i` with `i < q+1` we have
`z^(q+1) = c` with `η(c) = -1`, so `x = c^n • z^i` and `η(c^n) = (-1)^n`. With `i = j + 4 ℓ`
(`j < 4`) the paper's value `(-1)^ℓ (H_j + η(u) Z_j)` is `(-1)^ℓ (H_j + (-1)^n Z_j)`. -/

noncomputable section

namespace RegProd

open Finset

/-- The residue `i mod 4` as an element of `Fin 4`. -/
def jidx (i : ℕ) : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by norm_num)⟩

section Build

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- `build H Z`: `build 0 = ∑_j H_j` and, for `x = z^r`, `r = (q+1) n + (j + 4 ℓ)` with `j < 4`
and `j + 4 ℓ < q + 1`, `build x = (-1)^ℓ (H_j + (-1)^n Z_j)`. Here `H j k` is the `k`-th
coordinate of the vector `H_j`. -/
def build (z : F × F) (H Z : Fin 4 → Fin 4 → ℤ) (x : F × F) : Fin 4 → ℤ :=
  if x = 0 then fun k => ∑ j, H j k
  else fun k =>
    (-1) ^ ((Plane.expo z x % (Fintype.card F + 1)) / 4) *
      (H (jidx (Plane.expo z x % (Fintype.card F + 1))) k +
        (-1) ^ (Plane.expo z x / (Fintype.card F + 1)) *
          Z (jidx (Plane.expo z x % (Fintype.card F + 1))) k)

/-- The `±`-variant used for the left factor: value `(-1)^ℓ P_j` on the even-`n` half and
`(-1)^ℓ M_j` on the odd-`n` half (`P = (Y+X)/2`, `M = (Y-X)/2`), and `build2 0 = ∑_j (P_j+M_j)/2`. -/
def build2 (z : F × F) (P M : Fin 4 → Fin 4 → ℤ) (x : F × F) : Fin 4 → ℤ :=
  if x = 0 then fun k => (∑ j, (P j k + M j k)) / 2
  else fun k =>
    (-1) ^ ((Plane.expo z x % (Fintype.card F + 1)) / 4) *
      (if Even (Plane.expo z x / (Fintype.card F + 1))
        then P (jidx (Plane.expo z x % (Fintype.card F + 1))) k
        else M (jidx (Plane.expo z x % (Fintype.card F + 1))) k)

end Build

/-- Section 5 data. `tabB j k` is the `k`-th entry of the string `B_j` (rows `j = 0..3`). -/
def tabB : Fin 4 → Fin 4 → ℤ := ![![1, 1, 1, 0], ![0, 1, 1, 1], ![1, 0, -1, -1], ![-1, -1, 0, 1]]
def tabT : Fin 4 → Fin 4 → ℤ := ![![0, 0, 0, -1], ![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0]]
def tabY : Fin 4 → Fin 4 → ℤ := ![![0, -1, -1, 0], ![0, 0, 1, -1], ![1, 0, 0, 1], ![1, 1, 0, 0]]
def tabX : Fin 4 → Fin 4 → ℤ := ![![0, -1, 1, 0], ![0, 0, 1, 1], ![-1, 0, 0, 1], ![-1, 1, 0, 0]]
/-- `P_j = (Y_j + X_j)/2`. -/
def tabP : Fin 4 → Fin 4 → ℤ := fun j k => (tabY j k + tabX j k) / 2
/-- `M_j = (Y_j - X_j)/2`. -/
def tabM : Fin 4 → Fin 4 → ℤ := fun j k => (tabY j k - tabX j k) / 2

section Factors

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The right factor `A = build (B, T)`. -/
def Afac (z : F × F) : F × F → Fin 4 → ℤ := build z tabB tabT

/-- The left factor `U = build ((Y/2), (X/2))` of Section 5, as `build2 P M`. -/
def Ufac (z : F × F) : F × F → Fin 4 → ℤ := build2 z tabP tabM

/-- `W(n) = ∑_{ℓ < m} (-1)^ℓ η(det(1, z^(n+4ℓ)))`, `m = (q+1)/4`. -/
def Wfun (z : F × F) (n : ℕ) : ℤ :=
  ∑ l ∈ range ((Fintype.card F + 1) / 4),
    (-1) ^ l * Plane.eta (Plane.det ((1 : F), (0 : F)) (Plane.gpow z (n + 4 * l)))

/-- `K_{ij} = (-1)^i W(j - i)`, with `W(n - 4) = -W(n)` (the sign rule) for `j < i`. -/
def Kmat (z : F × F) : Matrix (Fin 4) (Fin 4) ℤ := fun i j =>
  (-1) ^ (i : ℕ) *
    (if (i : ℕ) ≤ (j : ℕ) then Wfun z ((j : ℕ) - (i : ℕ)) else -Wfun z ((j : ℕ) + 4 - (i : ℕ)))

/-- The plane Fourier transform with the determinant pairing, coordinate `k`.
The pairing is ψ(det(y, d)), reversed relative to the paper's ψ(c det(v, x)); this is why
`lemma5_fourier` carries −η(c). -/
def fhat (ψ : AddChar F ℂ) (f : F × F → Fin 4 → ℤ) (k : Fin 4) (d : F × F) : ℂ :=
  ∑ y, (f y k : ℂ) * ψ (Plane.det y d)

end Factors

end RegProd
