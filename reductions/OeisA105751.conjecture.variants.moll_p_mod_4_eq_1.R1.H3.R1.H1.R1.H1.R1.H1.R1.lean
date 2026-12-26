import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n ≤ 1000 → ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ n + 1 →
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 1000 → ∀ p : ℕ, p.Prime → p % 4 = 1 → p ≤ n + 1 →
    (p - 1) * padicValInt p (OeisA105751.a n) ≤
      n + (p - 1) * (Nat.log p (n + 1) + 1)

theorem main : H1 → H2 → OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R1_H1_R1_H1_R1_H1_R1
