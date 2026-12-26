import OMAReductions.R_oeis_a216539_R1_H2_R1

/-!
Split tail 65536 < p at 65836.
-/

namespace OMA.R_oeis_a216539_R1_H2_R1_H2_R1

open OMA.S_oeis_a216539

def H1 : Prop :=
  ∀ p : ℕ, 65536 < p → p ≤ 65836 → p.Prime → (¬ ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ p.sqrt ∧ ((p+q)/2).Prime) → ∃ t : ℕ, 0 < t ∧ p.sqrt < p-12*t ∧ ∀ ell : ℕ, ell.Prime → ell ≤ p.sqrt → ¬ ell ∣ (p-6*t)*(p-12*t)

def H2 : Prop :=
  ∀ p : ℕ, 65836 < p → p.Prime → (¬ ∃ q : ℕ, q.Prime ∧ 2 < q ∧ q ≤ p.sqrt ∧ ((p+q)/2).Prime) → ∃ t : ℕ, 0 < t ∧ p.sqrt < p-12*t ∧ ∀ ell : ℕ, ell.Prime → ell ≤ p.sqrt → ¬ ell ∣ (p-6*t)*(p-12*t)

theorem main : H1 → H2 → OMA.R_oeis_a216539_R1_H2_R1.H2 := by
  intro h1 h2 p hp hpr hnot
  by_cases hle : p ≤ 65836
  · exact h1 p hp hle hpr hnot
  · exact h2 p (by omega) hpr hnot

end OMA.R_oeis_a216539_R1_H2_R1_H2_R1
