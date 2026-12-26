import Mathlib


namespace OMA.S_mo_233806

/-- The Hilbert space: two copies (indexed by Bool) of little l two of the naturals. -/
noncomputable abbrev H := lp (fun _ : Bool × ℕ => ℂ) 2

/-- Orthonormal basis vector. -/
noncomputable def e (i : Bool × ℕ) : H := lp.single 2 i 1

/-- The two roots of x^2 - x - c = 0. -/
noncomputable def lam (c : ℝ) (s : Bool) : ℝ :=
  if s then 1/2 + Real.sqrt (c + 1/4) else 1/2 - Real.sqrt (c + 1/4)

/-- Eigenvalues of A. -/
noncomputable def a (q c : ℝ) (i : Bool × ℕ) : ℝ := lam c i.1 * q ^ (2 * i.2)

/-- Weights of the shift B. -/
noncomputable def w (q c : ℝ) (i : Bool × ℕ) : ℝ := Real.sqrt (a q c i - a q c i ^ 2 + c)

theorem main : ∀ q c : ℝ, 0 < q → q < 1 → 0 < c → ∃ A B : H →L[ℂ] H,
    (∀ i, A (e i) = (a q c i : ℂ) • e i) ∧
    (∀ s, B (e (s, 0)) = 0) ∧
    (∀ s n, B (e (s, n + 1)) = (w q c (s, n + 1) : ℂ) • e (s, n)) ∧
    ContinuousLinearMap.adjoint A = A ∧
    B * A = ((q : ℂ) ^ 2) • (A * B) ∧
    ContinuousLinearMap.adjoint B * B = A - A * A + (c : ℂ) • 1 ∧
    B * ContinuousLinearMap.adjoint B =
      ((q : ℂ) ^ 2) • A - ((q : ℂ) ^ 4) • (A * A) + (c : ℂ) • 1 ∧
    (∀ T : H →L[ℂ] H,
      (T * A = A * T ∧ T * B = B * T ∧
        T * ContinuousLinearMap.adjoint B = ContinuousLinearMap.adjoint B * T) ↔
      ∃ z : Bool → ℂ, ∀ i, T (e i) = z i.1 • e i) ∧
    (∀ S : H →L[ℂ] H,
      (∀ T : H →L[ℂ] H,
        (T * A = A * T ∧ T * B = B * T ∧
          T * ContinuousLinearMap.adjoint B = ContinuousLinearMap.adjoint B * T) →
        S * T = T * S) ↔
      (∀ i j : Bool × ℕ, i.1 ≠ j.1 → (S (e j) : Bool × ℕ → ℂ) i = 0)) := by
  sorry

end OMA.S_mo_233806
