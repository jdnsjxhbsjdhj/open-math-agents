import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 4 = 1 → ∀ n : ℕ, p ≤ n + 1 →
    ∀ u : ℤ, u ≠ 0 →
      OeisA105751.a n = (p : ℤ) ^ padicValNat p n.factorial * u →
      ¬ (p : ℤ)^((p.digits n).sum / (p - 1) + 2 * (Nat.log p (n + 1) + 1) + 1) ∣ u

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 4 = 1 → ∀ n : ℕ, p ≤ n + 1 →
    ∀ u : ℤ, u ≠ 0 →
      OeisA105751.a n = (p : ℤ) ^ padicValNat p n.factorial * u →
      ¬ (p : ℤ)^((p.digits n).sum / (p - 1) + 2 * (Nat.log p (n + 1) + 1) + 1) ∣ u

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3_H1_R1_H2_R1
