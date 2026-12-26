import OMAReductions.R_oeis_a306198_R2

/-!
Split H2 at a = 0.
-/

namespace OMA.R_oeis_a306198_R2_H2_R1

open OMA.S_oeis_a306198 Filter
open scoped Topology Classical

def H1 : Prop :=
  ∀ a : ℤ, a ≤ 0 → a ≠ -1 → (∀ k : ℕ, 2 ≤ k → ∀ x : ℤ, x^k ≠ a) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Q : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧ q ∣ p-1 ∧ (a : ZMod p)^((p-1)/q) = 1).card : ℝ) / N.primeCounting < ε

def H2 : Prop :=
  ∀ a : ℤ, 0 < a → a ≠ -1 → (∀ k : ℕ, 2 ≤ k → ∀ x : ℤ, x^k ≠ a) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ Q : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      (((Finset.range (N+1)).filter fun p =>
      p.Prime ∧ ∃ q : ℕ, Q ≤ q ∧ q.Prime ∧ q ∣ p-1 ∧ (a : ZMod p)^((p-1)/q) = 1).card : ℝ) / N.primeCounting < ε

theorem main : H1 → H2 → OMA.R_oeis_a306198_R2.H2 := by
  intro h1 h2 a
  by_cases hle : a ≤ 0
  · exact h1 a hle
  · exact h2 a (by omega)

end OMA.R_oeis_a306198_R2_H2_R1
