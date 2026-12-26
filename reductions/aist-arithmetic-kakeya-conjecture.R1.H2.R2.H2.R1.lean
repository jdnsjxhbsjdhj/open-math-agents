import OMAReductions.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → ∃ slopes : Finset ℚ, (-1 : ℚ) ∉ slopes ∧
    ∀ G : Finset (ℤ × ℤ), (0, 0) ∈ G → 3 ≤ G.card →
      2 ≤ (G.image Prod.fst).card → 2 ≤ (G.image Prod.snd).card →
      (G.image Prod.snd).card < (G.image Prod.fst).card →
      (G.image Prod.snd).card < (G.image fun p => p.1 - p.2).card →
      ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image Prod.snd).card : ℝ) ^ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ∨
      ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^
          (1 + 1 / ((m + 1 : ℕ) : ℝ))

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ slopes : Finset ℚ, (-1 : ℚ) ∉ slopes ∧
    ∀ G : Finset (ℤ × ℤ), (0, 0) ∈ G → 3 ≤ G.card →
      2 ≤ (G.image Prod.fst).card → 2 ≤ (G.image Prod.snd).card →
      (G.image Prod.snd).card < (G.image Prod.fst).card →
      (G.image Prod.snd).card < (G.image fun p => p.1 - p.2).card →
      ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image Prod.snd).card : ℝ) ^ (1 + 1 / ((m + 1 : ℕ) : ℝ)) ∨
      ∃ r ∈ slopes, ((G.image (fun p => p.1 - p.2)).card : ℝ) ≤
        ((G.image (fun p => (p.1 : ℚ) + r * (p.2 : ℚ))).card : ℝ) ^
          (1 + 1 / ((m + 1 : ℕ) : ℝ))

theorem main : H1 → H2 → OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_aist_arithmetic_kakeya_conjecture_R1_H2_R2_H2_R1
