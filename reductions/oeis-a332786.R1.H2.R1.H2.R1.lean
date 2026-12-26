import OMAReductions.R_oeis_a332786_R1_H2_R1

/-!
Split tail 1 < n at n = 300.
-/

namespace OMA.R_oeis_a332786_R1_H2_R1_H2_R1

open OMA.S_oeis_a332786

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 300 → ¬ n.Prime → ¬ 2 ∣ n → ¬ 3 ∣ n → (¬ ∃ p e : ℕ, p.Prime ∧ n = p^e) → ∃ p e m : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p^(e+1)*m ∧ ¬ (p : ℤ)^(2*e+3) ∣ a (p^e*m)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ n.Prime → ¬ 2 ∣ n → ¬ 3 ∣ n → (¬ ∃ p e : ℕ, p.Prime ∧ n = p^e) → ∃ p e m : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 < m ∧ ¬ p ∣ m ∧ n = p^(e+1)*m ∧ ¬ (p : ℤ)^(2*e+3) ∣ a (p^e*m)

theorem main : H1 → H2 → OMA.R_oeis_a332786_R1_H2_R1.H2 := by
  intro h1 h2 n hn hnp h2n h3n hpp
  by_cases hle : n ≤ 300
  · exact h1 n hn hle hnp h2n h3n hpp
  · exact h2 n (by omega) hnp h2n h3n hpp

end OMA.R_oeis_a332786_R1_H2_R1_H2_R1
