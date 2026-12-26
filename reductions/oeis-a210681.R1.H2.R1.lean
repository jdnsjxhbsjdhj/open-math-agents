import OMAReductions.R_oeis_a210681_R1

namespace OMA.R_oeis_a210681_R1_H2_R1

open OMA.S_oeis_a210681

/-- Certifies all even `10 ≤ m ≤ 38` via explicit sandwich-practical prime pairs `p, q ∈ {3, 5, 7, 17}` and practical centers `r ∈ {4, 6, 12}`. -/
def H1 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m ≤ 38 → Even m →
    ∃ s ∈ ({4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, 192, 198, 228, 240, 270,
      312, 420, 432, 462} : Finset ℕ).image (fun a => m - a),
      ∃ p q : ℕ, s = p + q ∧ p.Prime ∧ q.Prime ∧
        IsPractical (p - 1) ∧ IsPractical (p + 1) ∧
        IsPractical (q - 1) ∧ IsPractical (q + 1)

/-- Remaining even integers `40 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 40 ≤ m → Even m →
    ∃ s ∈ ({4, 6, 12, 18, 30, 42, 60, 72, 108, 150, 180, 192, 198, 228, 240, 270,
      312, 420, 432, 462} : Finset ℕ).image (fun a => m - a),
      ∃ p q : ℕ, s = p + q ∧ p.Prime ∧ q.Prime ∧
        IsPractical (p - 1) ∧ IsPractical (p + 1) ∧
        IsPractical (q - 1) ∧ IsPractical (q + 1)

theorem main : H1 → H2 → OMA.R_oeis_a210681_R1.H2 := by
  intro h1 h2 m hm10 hmev
  by_cases hle : m ≤ 38
  · exact h1 m hm10 hle hmev
  · obtain ⟨k, hk⟩ := hmev
    exact h2 m (by omega) ⟨k, hk⟩

end OMA.R_oeis_a210681_R1_H2_R1
