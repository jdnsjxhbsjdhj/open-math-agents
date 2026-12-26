import OMAReductions.R_oeis_a225868_R1

namespace OMA.R_oeis_a225868_R1_H2_R1

open OMA.S_oeis_a225868

/-- Eliminates `4 / 7` of all parameters `t` (`t % 7 ∈ {0, 2, 3, 4}`) unconditionally via factor-7 divisibility in `(30 * t + 31, 60 * t + 61, 3600 * t^2 + 7260 * t + 3661)`. -/
def H1 : Prop :=
  ∀ t : ℕ, t % 7 ∈ ({0, 2, 3, 4} : Finset ℕ) →
    (30 * t + 31).Prime → (60 * t + 61).Prime →
    (3600 * t ^ 2 + 7260 * t + 3661).Prime → ((60 * t + 61) ^ 3 - 2).Prime →
    ¬ InSeq ((60 * t + 61) ^ 3 - 2)

/-- Remaining `3 / 7` of parameters with `t % 7 ∈ {1, 5, 6}`. -/
def H2 : Prop :=
  ∀ t : ℕ, t % 7 ∈ ({1, 5, 6} : Finset ℕ) →
    (30 * t + 31).Prime → (60 * t + 61).Prime →
    (3600 * t ^ 2 + 7260 * t + 3661).Prime → ((60 * t + 61) ^ 3 - 2).Prime →
    ¬ InSeq ((60 * t + 61) ^ 3 - 2)

theorem main : H1 → H2 → OMA.R_oeis_a225868_R1.H2 := by
  intro h1 h2 t hp1 hp2 hp3 hp4
  have hmod : t % 7 = 0 ∨ t % 7 = 1 ∨ t % 7 = 2 ∨ t % 7 = 3 ∨
      t % 7 = 4 ∨ t % 7 = 5 ∨ t % 7 = 6 := by omega
  rcases hmod with h | h | h | h | h | h | h
  · exact h1 t (by simp [h]) hp1 hp2 hp3 hp4
  · exact h2 t (by simp [h]) hp1 hp2 hp3 hp4
  · exact h1 t (by simp [h]) hp1 hp2 hp3 hp4
  · exact h1 t (by simp [h]) hp1 hp2 hp3 hp4
  · exact h1 t (by simp [h]) hp1 hp2 hp3 hp4
  · exact h2 t (by simp [h]) hp1 hp2 hp3 hp4
  · exact h2 t (by simp [h]) hp1 hp2 hp3 hp4

end OMA.R_oeis_a225868_R1_H2_R1
