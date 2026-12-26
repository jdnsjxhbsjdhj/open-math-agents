import Mathlib

/-!
# Singular points of the varieties of Beukers, Cohen and Mellit

Source: https://mathoverflow.net/questions/395825

The post asks about the projective varieties V_lam of Beukers, Cohen and Mellit attached to hypergeometric data
over Q, and whether they are smooth, as claimed by some later authors. With positive integers p_1, ..., p_r and
q_1, ..., q_s of equal sum, V_lam is cut out in the projective space with coordinates x_1, ..., x_r,
y_1, ..., y_s by the two homogeneous equations

  x_1 + ... + x_r = y_1 + ... + y_s,    lam x_1^p_1 ... x_r^p_r = y_1^q_1 ... y_s^q_s.

`dFx` and `dFy` are the partial derivatives of the second equation (written out by the product rule); the
gradient of the first equation is (1, ..., 1, -1, ..., -1). The point is singular (the Jacobian matrix of
the two equations has rank below 2) when the gradient of the second equation is a multiple c of the
gradient of the first one, which is `Sing`.

`main` states:
1. (Torus part, characteristic 0, lam nonzero.) A point of V_lam with all coordinates nonzero is singular
   if and only if (x, y) is proportional to (p, q).
2. Hence the torus part of V_lam has a singular point if and only if lam p_1^p_1 ... p_r^p_r equals
   q_1^q_1 ... q_s^q_s: it is smooth for all other values of lam.
3. (Boundary, any field, any lam.) If r and s are at least 3, the point with x_3 = y_3 = 1 and all other
   coordinates 0 lies on V_lam and is singular, since the whole gradient of the second equation vanishes.
   So the projective variety V_lam itself is never smooth in that case.
-/

namespace OMA.S_mo_395825

variable {K : Type} [Field K] {r s : ℕ}

/-- The two equations of V_lam. -/
def OnV (p : Fin r → ℕ) (q : Fin s → ℕ) (lam : K) (x : Fin r → K) (y : Fin s → K) : Prop :=
  ∑ i, x i = ∑ j, y j ∧ lam * ∏ i, x i ^ p i = ∏ j, y j ^ q j

/-- The partial derivative of `lam * prod x_i^p_i - prod y_j^q_j` in `x i`. -/
def dFx (p : Fin r → ℕ) (lam : K) (x : Fin r → K) (i : Fin r) : K :=
  lam * (p i : K) * x i ^ (p i - 1) * ∏ k ∈ Finset.univ.erase i, x k ^ p k

/-- The partial derivative of `lam * prod x_i^p_i - prod y_j^q_j` in `y j`. -/
def dFy (q : Fin s → ℕ) (y : Fin s → K) (j : Fin s) : K :=
  -((q j : K) * y j ^ (q j - 1) * ∏ k ∈ Finset.univ.erase j, y k ^ q k)

/-- The gradient of the second equation is a multiple of the gradient of the first one. -/
def Sing (p : Fin r → ℕ) (q : Fin s → ℕ) (lam : K) (x : Fin r → K) (y : Fin s → K) : Prop :=
  ∃ c : K, (∀ i, dFx p lam x i = c) ∧ ∀ j, dFy q y j = -c

/-- The point with coordinate number 3 (index 2) equal to 1 and all others 0. -/
def e2 (n : ℕ) : Fin n → K := fun i => if (i : ℕ) = 2 then 1 else 0

theorem main :
    (∀ (K : Type) [Field K] [CharZero K] (r s : ℕ) (p : Fin r → ℕ) (q : Fin s → ℕ) (lam : K),
      (∀ i, 0 < p i) → (∀ j, 0 < q j) → ∑ i, p i = ∑ j, q j → lam ≠ 0 →
      (∀ (x : Fin r → K) (y : Fin s → K), (∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) → OnV p q lam x y →
        (Sing p q lam x y ↔ ∃ t : K, t ≠ 0 ∧ (∀ i, x i = t * p i) ∧ ∀ j, y j = t * q j)) ∧
      ((∃ (x : Fin r → K) (y : Fin s → K), (∀ i, x i ≠ 0) ∧ (∀ j, y j ≠ 0) ∧ OnV p q lam x y ∧
          Sing p q lam x y) ↔
        lam * ∏ i, (p i : K) ^ p i = ∏ j, (q j : K) ^ q j)) ∧
    (∀ (K : Type) [Field K] (r s : ℕ) (p : Fin r → ℕ) (q : Fin s → ℕ) (lam : K),
      3 ≤ r → 3 ≤ s → (∀ i, 0 < p i) → (∀ j, 0 < q j) →
      OnV p q lam (e2 r : Fin r → K) (e2 s : Fin s → K) ∧ (∀ i, dFx p lam (e2 r : Fin r → K) i = 0) ∧ (∀ j, dFy q (e2 s : Fin s → K) j = 0) ∧
        Sing p q lam (e2 r : Fin r → K) (e2 s : Fin s → K)) := by
  sorry

end OMA.S_mo_395825
