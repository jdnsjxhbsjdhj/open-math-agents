import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1

/-!
Split H4 at a = 300.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1_H4_R1

def H1 : Prop :=
  ∀ a q m : ℕ, a ≤ 300 → 5 ≤ m → 2 ≤ a → a ≤ m - 4 → Odd q → 9 ≤ q →
    (¬ ∃ p : ℕ, p.Prime ∧ 2 ^ a < p ∧ q = p ^ 2) →
    (¬ ∃ ps : List ℕ, 2 ≤ ps.length ∧ (∀ p ∈ ps, p.Prime) ∧
      (∀ i : Fin ps.length, 2 ^ a * (ps.take i.1).prod < ps[i]) ∧ q = ps.prod) →
    (¬ (q.Prime ∧ 2 ^ a < q)) →
    2 ^ (m - 1) < 2 ^ a * q → 2 ^ a * q < 2 ^ m →
    Erdos1160.g (2 ^ a * q) ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ a q m : ℕ, 300 < a → 5 ≤ m → 2 ≤ a → a ≤ m - 4 → Odd q → 9 ≤ q →
    (¬ ∃ p : ℕ, p.Prime ∧ 2 ^ a < p ∧ q = p ^ 2) →
    (¬ ∃ ps : List ℕ, 2 ≤ ps.length ∧ (∀ p ∈ ps, p.Prime) ∧
      (∀ i : Fin ps.length, 2 ^ a * (ps.take i.1).prod < ps[i]) ∧ q = ps.prod) →
    (¬ (q.Prime ∧ 2 ^ a < q)) →
    2 ^ (m - 1) < 2 ^ a * q → 2 ^ a * q < 2 ^ m →
    Erdos1160.g (2 ^ a * q) ≤ Erdos1160.g (2 ^ m)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1.H4 := by
  intro h1 h2 a q m
  by_cases h : a ≤ 300
  · exact h1 a q m h
  · exact h2 a q m (Nat.lt_of_not_ge h)

end OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H3_R2_H2_R1_H4_R1
