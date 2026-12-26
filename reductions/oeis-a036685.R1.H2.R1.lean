import OMAReductions.R_oeis_a036685_R1

namespace OMA.R_oeis_a036685_R1_H2_R1

open OMA.S_oeis_a036685

/-- Prunes the `28` P-positions `≤ 392` for `n > 400` and characterizes `g n = 0` without `sInf` or bitwise XOR. -/
def H1 : Prop :=
  (∀ n : ℕ, 400 < n →
    (n ∈ ({0, 1, 2, 4, 7, 10, 20, 23, 26, 50, 53, 270, 273, 276, 282, 285, 288,
      316, 334, 337, 340, 346, 359, 362, 365, 386, 389, 392, 566, 630, 633, 636, 639, 673, 676,
      682, 685, 923, 926, 929, 932, 1222} : Set ℕ) ↔
     n ∈ ({566, 630, 633, 636, 639, 673, 676, 682, 685, 923, 926, 929, 932, 1222} : Set ℕ))) ∧
  (∀ g : ℕ → ℕ, IsGrundyFunction g → ∀ n : ℕ,
    (g n = 0 ↔ ∀ a b : ℕ, 1 ≤ a → a < b → a + b = n → g a ≠ g b))

/-- Direct unequal-split characterization of the `14` Grundy P-positions above `400`. -/
def H2 : Prop :=
  ∀ g : ℕ → ℕ, IsGrundyFunction g → ∀ n : ℕ, 400 < n →
    ((∀ a b : ℕ, 1 ≤ a → a < b → a + b = n → g a ≠ g b) ↔
     n ∈ ({566, 630, 633, 636, 639, 673, 676, 682, 685, 923, 926, 929, 932, 1222} : Set ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a036685_R1.H2 := by
  intro h1 h2 g hg n hn
  rw [h1.2 g hg n, h1.1 n hn]
  exact h2 g hg n hn

end OMA.R_oeis_a036685_R1_H2_R1
