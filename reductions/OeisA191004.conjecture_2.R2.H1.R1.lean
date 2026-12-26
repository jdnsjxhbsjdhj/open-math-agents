import OMAReductions.R_OeisA191004_conjecture_2_R2

/-!
Split H1 interval 64 < m at m = 364.
-/

namespace OMA.R_OeisA191004_conjecture_2_R2_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 64 < m → m ≤ 364 → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ((Finset.Icc 2 (m / 2)).filter fun q =>
      q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m).Nonempty

def H2 : Prop :=
  ∀ m : ℕ, 364 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ((Finset.Icc 2 (m / 2)).filter fun q =>
      q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m).Nonempty

theorem main : H1 → H2 → OMA.R_OeisA191004_conjecture_2_R2.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 364
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA191004_conjecture_2_R2_H1_R1
