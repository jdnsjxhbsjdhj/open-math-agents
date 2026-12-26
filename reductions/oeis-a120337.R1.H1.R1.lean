import OMAReductions.R_oeis_a120337_R1

/-!
Split H1 interval 1 ≤ r at r = 301.
-/

namespace OMA.R_oeis_a120337_R1_H1_R1

open OMA.S_oeis_a120337

def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ 301 → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        Nat.choose
          (((Finset.range p).filter (fun k => 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k)).card)
          r : ℕ) : ℝ) / (Nat.primeCounting x : ℝ) ≤
      (1 / 2 : ℝ) ^ r / (r.factorial : ℝ) + ε

def H2 : Prop :=
  ∀ r : ℕ, 301 < r → ∀ ε : ℝ, 0 < ε → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ((∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime,
        Nat.choose
          (((Finset.range p).filter (fun k => 2 * k < p - 1 ∧ (p : ℤ) ∣ eulerE k)).card)
          r : ℕ) : ℝ) / (Nat.primeCounting x : ℝ) ≤
      (1 / 2 : ℝ) ^ r / (r.factorial : ℝ) + ε

theorem main : H1 → H2 → OMA.R_oeis_a120337_R1.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 301
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_oeis_a120337_R1_H1_R1
