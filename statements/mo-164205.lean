import Mathlib

/-!
# A rank 2 local system of weight 1 with rational traces that is not a Tate module

Source: https://mathoverflow.net/questions/164205

The post asks whether a rank 2 local system L of Z_l-modules on a smooth proper curve X over F_p, pure of
weight 1 and with traces of Frobenius in Q, comes from the Tate module of an elliptic curve over X.

Without a condition on the determinant the answer is no. Let Frobenius of F_p act on Z_l squared by the matrix
`M p` with rows (0, p) and (1, 0), and pull this back to X along the structure map to Spec F_p (a geometrically
constant local system). At a closed point of degree m, Frobenius acts by `M p ^ m`.

`main` states, for every prime p:
1. `M p` is invertible over Z_l for every prime l different from p (its determinant is not divisible by l).
2. The trace of `M p ^ m` is 2 p^(m/2) for m even and 0 for m odd, so all traces are in Q.
3. Every complex eigenvalue of `M p ^ m` has absolute value sqrt(p)^m, so L is pure of weight 1.
4. The determinant of `M p ^ m` is (-p)^m, which is not p^m for m odd.
For the Tate module of an elliptic curve the Weil pairing gives determinant p^m at a point of degree m. So
L is not the Tate module of an elliptic curve over any X with a closed point of odd degree (for example
X = P^1, or any X with an F_p-point).
-/

namespace OMA.S_mo_164205

/-- The matrix of Frobenius. -/
def M (p : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, (p : ℤ); 1, 0]

theorem main : ∀ p : ℕ, p.Prime →
    (∀ l : ℕ, l.Prime → l ≠ p → ¬ ((l : ℤ) ∣ (M p).det)) ∧
    (∀ m : ℕ, (M p ^ m).trace = if Even m then 2 * (p : ℤ) ^ (m / 2) else 0) ∧
    (∀ (m : ℕ) (z : ℂ),
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (M p ^ m).map (Int.cast : ℤ → ℂ)).det = 0 →
        ‖z‖ = Real.sqrt p ^ m) ∧
    (∀ m : ℕ, (M p ^ m).det = (-(p : ℤ)) ^ m) ∧
    (∀ m : ℕ, Odd m → (M p ^ m).det ≠ (p : ℤ) ^ m) := by
  sorry

end OMA.S_mo_164205
