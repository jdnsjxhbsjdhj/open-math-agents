import OMAReductions.R_oeis_a214321_R1

namespace OMA.R_oeis_a214321_R1_H2_R1

open OMA.S_oeis_a214321

/-- Every coprime pair `(u, v)` with `u + v ≤ 933` and `u + v ∉ known` satisfies `1 ≤ u`, `1 ≤ v`, `u ≠ v`, and `8 ≤ u + v` since `{1, 2, 3, 4, 5, 6, 7} ⊆ known`. -/
def H1 : Prop :=
  ∀ u v : ℕ, u.Coprime v → u + v ≤ 933 → u + v ∉ known →
    1 ≤ u ∧ 1 ≤ v ∧ u ≠ v ∧ 8 ≤ u + v

/-- Remaining non-degenerate coprime ratios with `1 ≤ u`, `1 ≤ v`, `u ≠ v`, and `8 ≤ u + v ≤ 933`. -/
def H2 : Prop :=
  ∀ j : ℕ, 10000 ≤ j → (a j % 2 = 0 ∧ a (j + 1) % 2 = 1 ∧ a (j + 2) % 2 = 0) →
    ∀ i : ℕ, i < (if a (j + 3) % 2 = 1 then 2 else 7) →
    ∀ u v : ℕ, u.Coprime v → 1 ≤ u → 1 ≤ v → u ≠ v → 8 ≤ u + v → u + v ≤ 933 → u + v ∉ known →
    a (j + i) * v ≠ a (j + i + 2) * u

theorem main : H1 → H2 → OMA.R_oeis_a214321_R1.H2 := by
  intro h1 h2 j hj ha i hi u v hcop hle hnot
  obtain ⟨hu1, hv1, hne, h8⟩ := h1 u v hcop hle hnot
  exact h2 j hj ha i hi u v hcop hu1 hv1 hne h8 hle hnot

end OMA.R_oeis_a214321_R1_H2_R1
