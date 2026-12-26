import OMAReductions.R_oeis_a341822_R1

namespace OMA.R_oeis_a341822_R1_H2_R1

open OMA.S_oeis_a341822

/-- Short chains (`l.length ≤ 3`) and chains whose first coordinate is nondecreasing require no reordering (`s = l`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (l : List (Fin n × Fin n × Fin n)), 7 < n → l.Pairwise TwoLess →
    (l.length ≤ 3 ∨ ∀ i j : Fin l.length, i < j → (l.get i).1 ≤ (l.get j).1) →
    ∃ s : List (Fin n × Fin n × Fin n),
      s.length = l.length ∧ s.Pairwise TwoLess ∧
        ∀ i j k m : Fin s.length, i < j → j < k → k < m →
          (s.get i).1 = (s.get k).1 → (s.get j).1 = (s.get m).1 → ¬ (s.get i).1 < (s.get j).1

/-- Remaining chains of length at least `4` with non-monotone first coordinate. -/
def H2 : Prop :=
  ∀ (n : ℕ) (l : List (Fin n × Fin n × Fin n)), 7 < n → l.Pairwise TwoLess →
    4 ≤ l.length → ¬ (∀ i j : Fin l.length, i < j → (l.get i).1 ≤ (l.get j).1) →
    ∃ s : List (Fin n × Fin n × Fin n),
      s.length = l.length ∧ s.Pairwise TwoLess ∧
        ∀ i j k m : Fin s.length, i < j → j < k → k < m →
          (s.get i).1 = (s.get k).1 → (s.get j).1 = (s.get m).1 → ¬ (s.get i).1 < (s.get j).1

theorem main : H1 → H2 → OMA.R_oeis_a341822_R1.H2 := by
  intro h1 h2 n l hn hpw
  by_cases hlen : l.length ≤ 3
  · exact h1 n l hn hpw (Or.inl hlen)
  · by_cases hmono : ∀ i j : Fin l.length, i < j → (l.get i).1 ≤ (l.get j).1
    · exact h1 n l hn hpw (Or.inr hmono)
    · exact h2 n l hn hpw (by omega) hmono

end OMA.R_oeis_a341822_R1_H2_R1
