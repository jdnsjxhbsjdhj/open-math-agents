import OMAReductions.R_Erdos158_erdos_158_R1

/-!
Count pairs in the first D blocks of length D. H1 is a finite
Cauchy-Schwarz estimate. Write b_i for the block counts, numbered from 1.
Summation by parts against 1/√i gives ∑ b_i/√i ≫ c √D log D
from the prefix bounds. Thus ∑ b_i² ≫ c² D log D, and the diagonal
can be absorbed since ∑ b_i ≤ (∑ b_i² + D)/2.

H2 asks for a subsequence with fewer close pairs than this threshold.
This is the open estimate. It concerns the average multiplicity of
differences below D, allowing individual differences to occur often.
-/

open Filter Real

namespace OMA.R_Erdos158_erdos_158_R1_H2_R2

/-- Finite counting lemma, uniform in the set and independent of sum multiplicities. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
    ∀ A : Set ℕ, (∀ i : ℕ, 1 ≤ i → i ≤ D →
      c ≤ (A ∩ .Iio (i * D)).ncard * ((i * D : ℕ) : ℝ) ^ (-1 / 2 : ℝ)) →
    δ * D * log D ≤ {p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧
    p.2 < D ^ 2 ∧ p.2 < p.1 + D}.ncard

/-- Sublogarithmic average short-difference multiplicity along a subsequence. -/
def H2 : Prop :=
  ∀ A : Set ℕ, A.Infinite → Erdos158.B2 2 A → ¬ IsSidon A →
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ D : ℕ, M ≤ D ∧
      ({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧
    p.2 < D ^ 2 ∧ p.2 < p.1 + D}.ncard : ℝ) < ε * D * log D

theorem main : H1 → H2 → OMA.R_Erdos158_erdos_158_R1.H2 := by
  intro hcount hsparse A hinf hB hS
  rw [liminf_eq]
  simp only [eventually_atTop]
  have upper : ∀ c : ℝ, (∃ m : ℕ, ∀ n ≥ m,
      c ≤ (A ∩ .Iio n).ncard * (n : ℝ) ^ (-1 / 2 : ℝ)) → c ≤ 0 := by
    rintro c ⟨m, hm⟩
    by_contra! hc
    obtain ⟨δ, hδ, d, hd⟩ := hcount c hc
    obtain ⟨D, hD, hsmall⟩ := hsparse A hinf hB hS δ hδ (max m d)
    obtain ⟨hmD, hdD⟩ := max_le_iff.mp hD
    apply hsmall.not_ge
    apply hd D hdD A
    intro i hi _
    exact hm _ (hmD.trans (Nat.le_mul_of_pos_left D hi))
  exact le_antisymm (csSup_le ⟨0, 0, fun n _ => by positivity⟩ upper)
    (le_csSup ⟨0, upper⟩ ⟨0, fun n _ => by positivity⟩)

end OMA.R_Erdos158_erdos_158_R1_H2_R2
