import Mathlib

/-!
Source: https://mathoverflow.net/questions/339212

Natural operations on differential forms, with all relations between them.

The model is the algebra of polynomial differential forms on affine n-space over a field of
characteristic zero. The basic operators are the wedge with dx i, the contraction with the i-th coordinate field, and the
partial derivatives. The exterior derivative d, the contraction with a polynomial vector field X,
and the Lie derivative are built from them, the last by the homotopy formula of Cartan.

An operation is natural if it commutes with the Lie derivatives along all vector fields. No locality or
bound on the order is assumed. The theorem is a presentation of the algebra of
all linear natural operations on forms:
generators are d and the degree projections p r; relations are d d = 0, p (r + 1) d = d p r, d p n = 0
(and that the projections are orthogonal idempotents with sum 1); each natural
operation is a combination of the p r and d (p r), and the 2 n + 1 operations p 0, ..., p n,
d (p 0), ..., d (p (n - 1)) are linearly independent. It is enough to test naturality on affine vector fields.
-/

namespace OMA.S_mo_339212

open MvPolynomial Finset

/-- Polynomial forms: w S is the coefficient of the product of the dx i, i in S, in increasing order. -/
abbrev Form (k : Type) [Field k] (n : ℕ) : Type := Finset (Fin n) → MvPolynomial (Fin n) k

variable {k : Type} [Field k] {n : ℕ}

/-- The sign from moving dx i to its place in S. -/
noncomputable def sgn (i : Fin n) (S : Finset (Fin n)) : MvPolynomial (Fin n) k :=
  (-1) ^ (S.filter (· < i)).card

/-- Left multiplication by dx i. -/
noncomputable def wedge (i : Fin n) : Form k n →ₗ[MvPolynomial (Fin n) k] Form k n where
  toFun w S := if i ∈ S then sgn i S * w (S.erase i) else 0
  map_add' v w := by funext S; by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' c w := by funext S; by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Contraction with the coordinate vector field i. -/
noncomputable def contr (i : Fin n) : Form k n →ₗ[MvPolynomial (Fin n) k] Form k n where
  toFun w S := if i ∈ S then 0 else sgn i S * w (insert i S)
  map_add' v w := by funext S; by_cases h : i ∈ S <;> simp [h, mul_add]
  map_smul' c w := by funext S; by_cases h : i ∈ S <;> simp [h, mul_left_comm]

/-- Partial derivative of all coefficients. -/
noncomputable def diff (i : Fin n) : Form k n →ₗ[k] Form k n where
  toFun w S := pderiv i (w S)
  map_add' v w := by funext S; simp
  map_smul' c w := by funext S; simp

/-- The exterior derivative. -/
noncomputable def d : Form k n →ₗ[k] Form k n :=
  ∑ i, ((wedge i).restrictScalars k) ∘ₗ diff i

/-- Contraction with the vector field with components X i. -/
noncomputable def contrX (X : Fin n → MvPolynomial (Fin n) k) :
    Form k n →ₗ[MvPolynomial (Fin n) k] Form k n := ∑ i, X i • contr i

/-- The Lie derivative, by the homotopy formula. -/
noncomputable def lie (X : Fin n → MvPolynomial (Fin n) k) : Form k n →ₗ[k] Form k n :=
  d ∘ₗ (contrX X).restrictScalars k + (contrX X).restrictScalars k ∘ₗ d

/-- Projection to forms of degree r. -/
noncomputable def proj (r : ℕ) : Form k n →ₗ[k] Form k n where
  toFun w S := if S.card = r then w S else 0
  map_add' v w := by funext S; by_cases h : S.card = r <;> simp [h]
  map_smul' c w := by funext S; by_cases h : S.card = r <;> simp [h]

/-- Vector fields with components of degree at most one. -/
def Affine (X : Fin n → MvPolynomial (Fin n) k) : Prop := ∀ i, (X i).totalDegree ≤ 1

/-- The combination of the operations p r and d (p r) with coefficients a and b. -/
noncomputable def comb (a b : ℕ → k) : Form k n →ₗ[k] Form k n :=
  ∑ r ∈ range (n + 1), (a r • proj r + b r • d ∘ₗ proj r)

theorem main : ∀ (k : Type) [Field k] [CharZero k] (n : ℕ),
    -- classification, from all vector fields or only from affine ones
    (∀ T : Form k n →ₗ[k] Form k n,
      ((∀ X, T ∘ₗ lie X = lie X ∘ₗ T) ↔ ∃ a b : ℕ → k, T = comb a b) ∧
      ((∀ X, Affine X → T ∘ₗ lie X = lie X ∘ₗ T) → ∃ a b : ℕ → k, T = comb a b)) ∧
    -- relations
    (d ∘ₗ d = (0 : Form k n →ₗ[k] Form k n)) ∧
    (∀ r, (proj (r + 1) ∘ₗ d : Form k n →ₗ[k] Form k n) = d ∘ₗ proj r) ∧
    (proj 0 ∘ₗ d = (0 : Form k n →ₗ[k] Form k n)) ∧
    (d ∘ₗ proj n = (0 : Form k n →ₗ[k] Form k n)) ∧
    -- no further linear relations
    (∀ a b : ℕ → k, (comb a b : Form k n →ₗ[k] Form k n) = 0 ↔
      (∀ r ≤ n, a r = 0) ∧ ∀ r < n, b r = 0) := by
  sorry

end OMA.S_mo_339212
