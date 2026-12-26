import OMAReductions.R_oeis_a099143_R1_H2_R1_H3_R1

/-!
Split H1 interval 1 ≤ k at k = 301.
-/

namespace OMA.R_oeis_a099143_R1_H2_R1_H3_R1_H1_R1

open OMA.S_oeis_a099143 (kempner)

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →
    ¬ Squarefree k → ¬ Squarefree (k + 6) → ¬ 3 ∣ k →
    kempner k = kempner (k + 6) →
    ¬ (kempner k).Prime →
    (∀ p e : ℕ, p.Prime → 2 ≤ e → kempner k ≠ p ^ e) →
    False

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → Odd k → ¬ k.Prime → ¬ (k + 6).Prime →
    ¬ Squarefree k → ¬ Squarefree (k + 6) → ¬ 3 ∣ k →
    kempner k = kempner (k + 6) →
    ¬ (kempner k).Prime →
    (∀ p e : ℕ, p.Prime → 2 ≤ e → kempner k ≠ p ^ e) →
    False

theorem main : H1 → H2 → OMA.R_oeis_a099143_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a099143_R1_H2_R1_H3_R1_H1_R1
