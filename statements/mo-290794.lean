import Mathlib

/- Algebraic core of the Borcherds product example F_3(a,b,c) = sum_{m,n in Z} a^{m^2} b^{n^2} c^{mn}
and its exponent sequence sum_{n>=0} k(n) q^n = 1 / sum_{n>=0} (-1)^n q^{n^2} from mo-290794.
We prove:
1. The signed theta series theta_-(q) = sum_{n>=0} (-1)^n q^{n^2} in Z[[q]] is a unit in Z[[q]],
   so there exists a unique power series K(q) in Z[[q]] with K(q) * theta_-(q) = 1.
2. The coefficients k(n) = coeff n K satisfy k(0) = 1 and the exact recurrence
   k(n) + sum_{j >= 1, j^2 <= n} (-1)^j * k(n - j^2) = 0 for all n >= 1,
   giving initial values k(0)=1, k(1)=1, k(2)=1, k(3)=1, k(4)=0, k(5)=-1.
3. The hexagonal quadratic form Q(m, n) = m^2 + m*n + n^2 arising from F_3(q, q, q) is
   positive definite, never congruent to 2 mod 3, and invariant under the order-6 Eisenstein
   rotation R(m, n) = (-n, m + n), which acts freely on Z^2 \ {(0, 0)}.
This formalizes the exact exponent-series and quadratic-form structure stated in mo-290794;
it does not formalize the analytic convergence or proof of Borcherds' infinite product identity. -/
namespace OMA.S_mo_290794

/-- Signed theta series theta_-(q) = sum_{j>=0} (-1)^j q^{j^2} in Z[[q]]. -/
noncomputable def thetaMinus : PowerSeries ℤ :=
  PowerSeries.mk fun n =>
    if Nat.sqrt n * Nat.sqrt n = n then (-1 : ℤ) ^ Nat.sqrt n else 0

/-- Hexagonal quadratic form Q(m, n) = m^2 + m*n + n^2 from F_3(q, q, q). -/
def hexForm (m n : ℤ) : ℤ := m * m + m * n + n * n

/-- Order-6 Eisenstein unit rotation R(m, n) = (-n, m + n) on Z x Z. -/
def eisRot (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + p.2)

theorem main :
    (∃! K : PowerSeries ℤ, K * thetaMinus = 1 ∧
      PowerSeries.coeff 0 K = 1 ∧
      (∀ n : ℕ, 1 ≤ n →
        ∑ j ∈ (Finset.range (Nat.sqrt n + 1)),
          (-1 : ℤ) ^ j * PowerSeries.coeff (n - j * j) K = 0) ∧
      PowerSeries.coeff 1 K = 1 ∧
      PowerSeries.coeff 2 K = 1 ∧
      PowerSeries.coeff 3 K = 1 ∧
      PowerSeries.coeff 4 K = 0 ∧
      PowerSeries.coeff 5 K = -1) ∧
    (∀ m n : ℤ, 0 ≤ hexForm m n) ∧
    (∀ m n : ℤ, hexForm m n = 0 ↔ m = 0 ∧ n = 0) ∧
    (∀ m n : ℤ, hexForm m n % 3 ≠ 2) ∧
    (∀ p : ℤ × ℤ, hexForm (eisRot p).1 (eisRot p).2 = hexForm p.1 p.2) ∧
    (∀ p : ℤ × ℤ, eisRot^[6] p = p) ∧
    (∀ p : ℤ × ℤ, p ≠ (0, 0) →
      eisRot p ≠ p ∧ eisRot^[2] p ≠ p ∧ eisRot^[3] p ≠ p ∧
      eisRot^[4] p ≠ p ∧ eisRot^[5] p ≠ p) := by
  sorry

end OMA.S_mo_290794
