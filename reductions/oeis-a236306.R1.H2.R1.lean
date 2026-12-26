import OMAReductions.R_oeis_a236306_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a236306_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → 7 < q → (∀ t : ℕ, q ≠ 2^t+1) → ¬ ((q-1)/2).Prime →
    ∃ p : ℕ, p.Prime ∧ p < q ∧
      ((p : ℕ) : ZMod q) ≠ 0 ∧ (∀ d : ℕ, d.Prime → d ∣ q-1 → ((p : ℕ) : ZMod q)^((q-1)/d) ≠ 1) ∧
      ((Nat.factorial p : ℕ) : ZMod q) ≠ 0 ∧
      (∀ d : ℕ, d.Prime → d ∣ q-1 → ((Nat.factorial p : ℕ) : ZMod q)^((q-1)/d) ≠ 1)

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → 7 < q → (∀ t : ℕ, q ≠ 2^t+1) → ¬ ((q-1)/2).Prime →
    ∃ p : ℕ, p.Prime ∧ p < q ∧
      ((p : ℕ) : ZMod q) ≠ 0 ∧ (∀ d : ℕ, d.Prime → d ∣ q-1 → ((p : ℕ) : ZMod q)^((q-1)/d) ≠ 1) ∧
      ((Nat.factorial p : ℕ) : ZMod q) ≠ 0 ∧
      (∀ d : ℕ, d.Prime → d ∣ q-1 → ((Nat.factorial p : ℕ) : ZMod q)^((q-1)/d) ≠ 1)

theorem main : H1 → H2 → OMA.R_oeis_a236306_R1.H2 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_oeis_a236306_R1_H2_R1
