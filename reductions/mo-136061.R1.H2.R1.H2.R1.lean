import OMAReductions.R_mo_136061_R1_H2_R1

/-! The first two contact comparisons use different numbers of positive contact orbits.

Credit: @Midvoy
-/

namespace OMA.R_mo_136061_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (N : ℕ), 5 ≤ N → N ≤ 20 →
    let ball := fun (a b : ℕ → ℝ) =>
      (a 0 = 0 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
        ∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, |∑ j ∈ Finset.range (N+1),
        (a j*Real.cos ((j:ℝ)*t)+b j*Real.sin ((j:ℝ)*t))| ≤ 1
    let score := fun (a b : ℕ → ℝ) => ∑ j ∈ Finset.range (N+1),
      (8/((j:ℝ)^2-1))*(a j^2+b j^2)
    let phased := fun (a b : ℕ → ℝ) => ∃ φ : ℝ, ∀ j ∈ Finset.range (N+1),
      b j*Real.cos ((j:ℝ)*φ)=a j*Real.sin ((j:ℝ)*φ)
    ∀ a b, ball a b → (∀ A B, ball A B → score A B ≤ score a b) → phased a b

def H2 : Prop :=
  ∀ (N : ℕ), 21 ≤ N → N ≤ 32 →
    let ball := fun (a b : ℕ → ℝ) =>
      (a 0 = 0 ∧ b 0 = 0 ∧ a 1 = 0 ∧ b 1 = 0 ∧
        ∀ j ≤ N, 0 < j → Even j → a j = 0 ∧ b j = 0) ∧
      ∀ t : ℝ, |∑ j ∈ Finset.range (N+1),
        (a j*Real.cos ((j:ℝ)*t)+b j*Real.sin ((j:ℝ)*t))| ≤ 1
    let score := fun (a b : ℕ → ℝ) => ∑ j ∈ Finset.range (N+1),
      (8/((j:ℝ)^2-1))*(a j^2+b j^2)
    let phased := fun (a b : ℕ → ℝ) => ∃ φ : ℝ, ∀ j ∈ Finset.range (N+1),
      b j*Real.cos ((j:ℝ)*φ)=a j*Real.sin ((j:ℝ)*φ)
    ∀ a b, ball a b → (∀ A B, ball A B → score A B ≤ score a b) → phased a b

theorem main : H1 → H2 → OMA.R_mo_136061_R1_H2_R1.H2 := by
  intro a b N lo hi
  by_cases ha : N≤20
  · exact a N (by omega) ha
  exact b N (by omega) hi

end OMA.R_mo_136061_R1_H2_R1_H2_R1
