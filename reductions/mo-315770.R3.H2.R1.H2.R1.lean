import OMAReductions.R_mo_315770_R3_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_mo_315770_R3_H2_R1_H2_R1

open OMA.R_mo_315770_R3

def H1 : Prop :=
  ∀ m p : ℕ, m ≤ 300 → 1 < m → ¬ IsPrimePow m → p.Prime → (∀ q ∈ m.primeFactors, q ≤ p) →
    p*m+1 ∣ Nat.lcm (m.divisors.lcm fun d => d+1)
      ((m.divisors.erase 1).lcm fun d => d-1) → ∃ r ∈ m.divisors.erase m, ¬ p*r+1 ∣ Nat.lcm (m.divisors.lcm fun s => s+1)
      ((m.divisors.erase r).lcm fun s => Nat.dist r s / Nat.gcd r (Nat.dist r s))

def H2 : Prop :=
  ∀ m p : ℕ, 300 < m → 1 < m → ¬ IsPrimePow m → p.Prime → (∀ q ∈ m.primeFactors, q ≤ p) →
    p*m+1 ∣ Nat.lcm (m.divisors.lcm fun d => d+1)
      ((m.divisors.erase 1).lcm fun d => d-1) → ∃ r ∈ m.divisors.erase m, ¬ p*r+1 ∣ Nat.lcm (m.divisors.lcm fun s => s+1)
      ((m.divisors.erase r).lcm fun s => Nat.dist r s / Nat.gcd r (Nat.dist r s))

theorem main : H1 → H2 → OMA.R_mo_315770_R3_H2_R1.H2 := by
  intro h1 h2 m p
  by_cases hle : m ≤ 300
  · exact h1 m p hle
  · exact h2 m p (by omega)

end OMA.R_mo_315770_R3_H2_R1_H2_R1
