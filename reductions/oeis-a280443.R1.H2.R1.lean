import OMAReductions.R_oeis_a280443_R1

namespace OMA.R_oeis_a280443_R1_H2_R1

/-- Unconditional discharge of the infinite progressions `n % 5 = 2` (via `p = 11`) and `n % 8 = 5` (via `p = 17`) for all `9 ≤ n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 ≤ n → (n % 5 = 2 ∨ n % 8 = 5) → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ 2 * n ∧
    let t := (p - 1) / 2
    let Q : Polynomial (ZMod p) :=
      ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
        (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) ^ 2
    (∑ i ∈ Finset.range (n / t + 1),
      ((-1 : ZMod p) ^ t) ^ i * Q.coeff (n - i * t)) = 0

/-- Remaining residue classes outside `n % 5 = 2` and `n % 8 = 5`. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ (n % 5 = 2 ∨ n % 8 = 5) → ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ 2 * n ∧
    let t := (p - 1) / 2
    let Q : Polynomial (ZMod p) :=
      ∏ j ∈ (Finset.range t).filter (fun j => j % 2 = 1),
        (1 + Polynomial.C (((2 * j + 1 : ℕ) : ZMod p) ^ 2) * Polynomial.X) ^ 2
    (∑ i ∈ Finset.range (n / t + 1),
      ((-1 : ZMod p) ^ t) ^ i * Q.coeff (n - i * t)) = 0

theorem main : H1 → H2 → OMA.R_oeis_a280443_R1.H2 := by
  intro h1 h2
  obtain ⟨N, hN⟩ := h2
  refine ⟨max 9 N, fun n hn => ?_⟩
  by_cases hres : n % 5 = 2 ∨ n % 8 = 5
  · exact h1 n ((le_max_left 9 N).trans hn) hres
  · exact hN n ((le_max_right 9 N).trans hn) hres

end OMA.R_oeis_a280443_R1_H2_R1
