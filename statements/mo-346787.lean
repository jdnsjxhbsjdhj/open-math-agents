import Mathlib

/- The cotangent bundle of the torus M = T^n, lifted to coordinates x = (q, p) in R^n x R^n
with q periodic modulo 2 pi. J is the complex structure of the holomorphic coordinates
w_k = q_k + i p_k, invariant under q translations, so it descends to T*T^n. The function
phi = sum of p_k^2 is exhausting on T*T^n. With the Cieliebak-Eliashberg convention
omega_phi = - d (d phi o J) we show omega_phi = 2 omega_can at every point, J is tamed by
omega_can and by omega_phi, and the fiber scaling (q, p) -> (q, 2 p) pulls omega_can back to
omega_phi. -/
namespace OMA.S_mo_346787

/-- The complex structure: J (a, b) = (-b, a), i.e. J d/dq = d/dp and J d/dp = - d/dq. -/
def J (n : ℕ) (v : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) := (-v.2, v.1)

/-- The canonical symplectic form sum dq_k wedge dp_k (constant in these coordinates). -/
def omegaCan (n : ℕ) (v w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∑ k, (v.1 k * w.2 k - v.2 k * w.1 k)

/-- The exhausting function phi = sum of p_k^2. -/
def phi (n : ℕ) (x : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ := ∑ k, x.2 k ^ 2

/-- The one form d phi o J, evaluated at the point x on the vector w. -/
noncomputable def dC (n : ℕ) (x w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  deriv (fun t : ℝ => phi n (x + t • J n w)) 0

/-- omega_phi = - d (d phi o J), using the formula for d of a one form on constant fields. -/
noncomputable def omegaPhi (n : ℕ) (x v w : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  -(deriv (fun t : ℝ => dC n (x + t • v) w) 0 - deriv (fun t : ℝ => dC n (x + t • w) v) 0)

/-- The holomorphic coordinate w = q + i p of a vector. -/
noncomputable def toC (n : ℕ) (v : (Fin n → ℝ) × (Fin n → ℝ)) : Fin n → ℂ :=
  fun k => (v.1 k : ℂ) + (v.2 k : ℂ) * Complex.I

theorem main : ∀ n : ℕ,
    (∀ v, J n (J n v) = -v) ∧
    (∀ v, toC n (J n v) = Complex.I • toC n v) ∧
    (∀ (x : (Fin n → ℝ) × (Fin n → ℝ)) (m : Fin n → ℤ),
      phi n (x + ((fun k => 2 * Real.pi * (m k : ℝ)), 0)) = phi n x) ∧
    (∀ c : ℝ, ∀ x, phi n x ≤ c → ∀ k, |x.2 k| ≤ Real.sqrt c) ∧
    (∀ x v w, omegaPhi n x v w = 2 * omegaCan n v w) ∧
    (∀ v w, omegaCan n (J n v) (J n w) = omegaCan n v w) ∧
    (∀ v, v ≠ 0 → 0 < omegaCan n v (J n v)) ∧
    (∀ x v, v ≠ 0 → 0 < omegaPhi n x v (J n v)) ∧
    (∀ x v w, omegaCan n (v.1, (2 : ℝ) • v.2) (w.1, (2 : ℝ) • w.2) = omegaPhi n x v w) := by
  sorry

end OMA.S_mo_346787
