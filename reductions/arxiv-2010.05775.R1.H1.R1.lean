import OMAReductions.R_arxiv_2010_05775_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_arxiv_2010_05775_R1_H1_R1

def H1 : Prop :=
  ∀ a b n : ℕ, a ≤ 300 → 0 < a → 0 < b → Nat.Coprime a b → Even n →
    (∀ y z : ℕ, n ≠ y ^ 2 + z ^ 2) →
    ∃ w x y z : ℚ, (n : ℚ) = (a : ℚ) * w ^ 4 + (b : ℚ) * x ^ 4 + y ^ 2 + z ^ 2

def H2 : Prop :=
  ∀ a b n : ℕ, 300 < a → 0 < a → 0 < b → Nat.Coprime a b → Even n →
    (∀ y z : ℕ, n ≠ y ^ 2 + z ^ 2) →
    ∃ w x y z : ℚ, (n : ℚ) = (a : ℚ) * w ^ 4 + (b : ℚ) * x ^ 4 + y ^ 2 + z ^ 2

theorem main : H1 → H2 → OMA.R_arxiv_2010_05775_R1.H1 := by
  intro h1 h2 a b n
  by_cases h : a ≤ 300
  · exact h1 a b n h
  · exact h2 a b n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2010_05775_R1_H1_R1
