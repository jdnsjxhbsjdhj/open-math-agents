import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1

/-!
Split H1 at L = 300.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ L R₀ : ℕ, L ≤ 300 → 16 ≤ R₀ → R₀ ≤ 85 → 1 ≤ L →
    ∃ K : ℕ, 2 * R₀ + L ≤ K ∧
      ∀ S : Finset ℕ, (↑S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) → IsSidon (↑S : Set ℕ) →
        ∃ R ∈ Set.Icc R₀ (2 * R₀),
          2 ^ L * (S.filter (fun a => 2 ^ R < a ∧ a ≤ 2 ^ (R + L))).card ^ 2 * (R + L) ≤
            2 ^ (R + L)

def H2 : Prop :=
  ∀ L R₀ : ℕ, 300 < L → 16 ≤ R₀ → R₀ ≤ 85 → 1 ≤ L →
    ∃ K : ℕ, 2 * R₀ + L ≤ K ∧
      ∀ S : Finset ℕ, (↑S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) → IsSidon (↑S : Set ℕ) →
        ∃ R ∈ Set.Icc R₀ (2 * R₀),
          2 ^ L * (S.filter (fun a => 2 ^ R < a ∧ a ≤ 2 ^ (R + L))).card ^ 2 * (R + L) ≤
            2 ^ (R + L)

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1.H1 := by
  intro h1 h2 L R₀
  by_cases hle : L ≤ 300
  · exact h1 L R₀ hle
  · exact h2 L R₀ (by omega)

end OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R1_H1_R1
