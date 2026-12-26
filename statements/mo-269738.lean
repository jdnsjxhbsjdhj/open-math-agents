import Mathlib

/-!
# Euclidean Travelling Salesman Problem in the Complex Plane

Source: https://mathoverflow.net/questions/269738

We model Euclidean TSP instances as finite point configurations `z : Fin n → ℂ` in the complex
plane and closed tours as permutations `σ : Equiv.Perm (Fin n)` with total Euclidean length
`tourLength hn z σ = ∑ i : Fin n, ‖z (σ i) - z (σ (cycNext hn i))‖`.

We establish three foundational complex-plane TSP results:
1. Complex affine equivariance: scaling and translating by `z ↦ a * z + b` scales every tour
   length by `‖a‖`.
2. Uncrossing characterization of optimal tours: in any optimal tour on `n ≥ 4` complex points,
   no two non-adjacent edges properly cross in `ℂ`.
3. Exact optimal tour on the `n`-th roots of unity (zeros of `z^n - 1` on the unit circle):
   for every `n ≥ 2`, every tour has length at least `2 * n * Real.sin (Real.pi / n)`, with
   equality attained by the canonical cyclic tour `Equiv.refl (Fin n)`.
-/

namespace OMA.S_mo_269738

/-- Cyclic successor on `Fin n` for `n > 0`. -/
def cycNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩

/-- Total Euclidean length of the closed tour `σ` visiting `z : Fin n → ℂ`. -/
noncomputable def tourLength {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i : Fin n, ‖z (σ i) - z (σ (cycNext hn i))‖

/-- Two directed segments `(a, b)` and `(c, d)` in `ℂ` properly cross if their open segments
intersect and their direction vectors are not `ℝ`-collinear (`Im((b - a) * conj(d - c)) ≠ 0`). -/
def properlyCross (a b c d : ℂ) : Prop :=
  (∃ s t : ℝ, 0 < s ∧ s < 1 ∧ 0 < t ∧ t < 1 ∧
    ((1 - s : ℝ) : ℂ) * a + (s : ℂ) * b = ((1 - t : ℝ) : ℂ) * c + (t : ℂ) * d) ∧
  ((b - a) * starRingEnd ℂ (d - c)).im ≠ 0

/-- The `n`-th roots of unity `ζ_n^k = exp(2πi k / n)` as zeros of `z^n - 1` in `ℂ`. -/
noncomputable def rootsOfUnity (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) / (n : ℂ))

/-- Complex affine equivariance, the uncrossing characterization of optimal tours in `ℂ`,
and the exact optimal Euclidean TSP length `2 n sin(π / n)` on the `n`-th roots of unity. -/
theorem main :
    (∀ (n : ℕ) (hn : 0 < n) (z : Fin n → ℂ) (a b : ℂ) (σ : Equiv.Perm (Fin n)),
      tourLength hn (fun k => a * z k + b) σ = ‖a‖ * tourLength hn z σ) ∧
    (∀ (n : ℕ) (hn : 4 ≤ n) (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)),
      (∀ τ : Equiv.Perm (Fin n), tourLength (by omega) z σ ≤ tourLength (by omega) z τ) →
      ∀ i j : Fin n, i ≠ j → cycNext (by omega) i ≠ j → cycNext (by omega) j ≠ i →
        ¬ properlyCross (z (σ i)) (z (σ (cycNext (by omega) i)))
            (z (σ j)) (z (σ (cycNext (by omega) j)))) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n),
      (∀ σ : Equiv.Perm (Fin n),
        2 * (n : ℝ) * Real.sin (Real.pi / n) ≤ tourLength (by omega) (rootsOfUnity n) σ) ∧
      tourLength (by omega) (rootsOfUnity n) (Equiv.refl (Fin n)) =
        2 * (n : ℝ) * Real.sin (Real.pi / n)) := by
  sorry

end OMA.S_mo_269738
