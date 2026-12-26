import Mathlib

/- Generalized Weyl-type eigenvalue counting bounds for elliptic Fourier multipliers of order m > 0 acting on sections of a rank-r trivial vector bundle over the flat n-torus. Given a symbol p : (Fin n → ℤ) → ℝ satisfying a * ‖v‖_∞^m ≤ p v ≤ b * ‖v‖_∞^m with 0 < a ≤ b, the eigenvalue counting function N(R) = r * #{v | p v ≤ R} satisfies explicit two-sided bounds r * (2 * ⌊(R / b)^(1 / m)⌋₊ + 1)^n ≤ N(R) ≤ r * (2 * ⌊(R / a)^(1 / m)⌋₊ + 1)^n for all R ≥ 0, establishing the exact R^(n/m) growth exponent. -/
namespace OMA.S_mo_199780

/-- The supremum norm on `ℤ^n`, valued in `ℝ`. -/
noncomputable def supNorm {n : ℕ} (v : Fin n → ℤ) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    ((Finset.univ.sup' h fun i => (v i).natAbs) : ℝ)
  else
    0

/-- The finite set of lattice points `v ∈ ℤ^n` with `p v ≤ R` (defined for all `p` via the
explicit enclosing box given by the ellipticity lower bound). -/
noncomputable def countBox {n : ℕ} (p : (Fin n → ℤ) → ℝ) (a m R : ℝ) : ℕ :=
  let B : ℤ := Nat.floor ((R / a) ^ (1 / m))
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n => Finset.Icc (-B) B
  (box.filter fun v => p v ≤ R).card

/-- Every lattice point with `p v ≤ R` lies inside the box `[-⌊(R/a)^(1/m)⌋, ⌊(R/a)^(1/m)⌋]^n`,
and the rank-`r` eigenvalue counting function satisfies the two-sided Weyl bounds
`r * (2 * ⌊(R/b)^(1/m)⌋ + 1)^n ≤ r * countBox p a m R ≤ r * (2 * ⌊(R/a)^(1/m)⌋ + 1)^n`. -/
theorem main : ∀ {n r : ℕ} (a b m R : ℝ), 0 < a → a ≤ b → 0 < m → 0 ≤ R →
    ∀ (p : (Fin n → ℤ) → ℝ),
    (∀ v : Fin n → ℤ, a * (supNorm v) ^ m ≤ p v) →
    (∀ v : Fin n → ℤ, p v ≤ b * (supNorm v) ^ m) →
    (∀ v : Fin n → ℤ, p v ≤ R →
      ∀ i : Fin n, |(v i : ℝ)| ≤ (Nat.floor ((R / a) ^ (1 / m)) : ℝ)) ∧
    r * (2 * Nat.floor ((R / b) ^ (1 / m)) + 1) ^ n ≤ r * countBox p a m R ∧
    r * countBox p a m R ≤ r * (2 * Nat.floor ((R / a) ^ (1 / m)) + 1) ^ n := by
  sorry

end OMA.S_mo_199780
