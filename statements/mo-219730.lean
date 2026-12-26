import Mathlib

/-!
Source: https://mathoverflow.net/questions/219730
Credit: @Kay0k1

Algebraic foundations of Grothendieck's p-curvature criterion for linear ODEs
over a field K of prime characteristic p:
1. Field of constants: a polynomial f in K[x] has derivative 0 iff all
   coefficients at indices not divisible by p vanish (so ker(d/dx) = K[x^p]).
2. Nilpotence of derivation: (d/dx)^p = 0 on K[x].
3. p-curvature linearity: for any first-order system Y' = A Y with
   A in Mat_n(K[x]) and connection conn(A)(v) = v' - A v, the p-th iterate
   conn(A)^[p] is strictly K[x]-linear (i.e., a matrix operator, the
   Grothendieck p-curvature Psi_p(A)).
4. Fundamental solution criterion (easy direction of Grothendieck-Katz):
   if Y' = A Y has n linearly independent polynomial solutions (det Y != 0),
   then the p-curvature vanishes identically: conn(A)^[p] w = 0 for all w.
-/

namespace OMA.S_mo_219730

noncomputable def conn {K : Type} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (Polynomial K))
    (v : Fin n → Polynomial K) : Fin n → Polynomial K :=
  fun i => Polynomial.derivative (v i) - A.mulVec v i

theorem main :
  ∀ (K : Type) (p : ℕ) [Field K] [Fact p.Prime] [CharP K p],
    (∀ f : Polynomial K, Polynomial.derivative f = 0 ↔ ∀ k : ℕ, ¬ p ∣ k → f.coeff k = 0) ∧
    (∀ f : Polynomial K, Polynomial.derivative^[p] f = 0) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (Polynomial K))
       (f : Polynomial K) (v : Fin n → Polynomial K),
       (conn A)^[p] (f • v) = f • (conn A)^[p] v) ∧
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) (Polynomial K))
       (Y : Matrix (Fin n) (Fin n) (Polynomial K)),
       Y.det ≠ 0 →
       (∀ j : Fin n, conn A (fun i => Y i j) = 0) →
       ∀ w : Fin n → Polynomial K, (conn A)^[p] w = 0) := by
  sorry

end OMA.S_mo_219730
