import OMAReductions.R_arxiv_2307_09736_R3_H2_R1

/-!
Split H1 interval 64 < m at m = 364.
-/

namespace OMA.R_arxiv_2307_09736_R3_H2_R1_H1_R1

open Finset Matrix

def H1 : Prop :=
  ∀ m : ℕ, 64 < m → m ≤ 364 → (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) →
    ∃ H : Matrix (Fin (4*m)) (Fin (4*m)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

def H2 : Prop :=
  ∀ m : ℕ, 364 < m → (¬ ∃ l : List ℕ, l.prod = 4*m ∧ ∀ r ∈ l,
      r = 2 ∨ (∃ j : ℕ, 0 < j ∧ j ≤ 64 ∧ r = 4*j) ∨
      ∃ q : ℕ, IsPrimePow q ∧ Odd q ∧ r = (if q % 4 = 3 then q+1 else 2*(q+1))) →
    ∃ H : Matrix (Fin (4*m)) (Fin (4*m)) ℤ, H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ 3

theorem main : H1 → H2 → OMA.R_arxiv_2307_09736_R3_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 364
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_arxiv_2307_09736_R3_H2_R1_H1_R1
