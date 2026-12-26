import OMAReductions.R_oeis_a254576_R1_H2_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p c : ℕ, p ≤ 300 → p.Prime → 4 ≤ c → Squarefree (p - 2) → 3 ∣ p - 2 →
    Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 →
    p - 1 ≠ Nat.totient (p - 2) * c

def H2 : Prop :=
  ∀ p c : ℕ, 300 < p → p.Prime → 4 ≤ c → Squarefree (p - 2) → 3 ∣ p - 2 →
    Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 →
    p - 1 ≠ Nat.totient (p - 2) * c

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p c
  by_cases hle : p ≤ 300
  · exact h1 p c hle
  · exact h2 p c (by omega)

end OMA.R_oeis_a254576_R1_H2_R1_H1_R1_H2_R1
