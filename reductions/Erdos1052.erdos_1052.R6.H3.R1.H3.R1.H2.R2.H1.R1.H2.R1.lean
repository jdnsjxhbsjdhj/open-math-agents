import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1

/-!
Split H2 at t = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → ∃ C : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    padicValNat 2 (padicValNat 2 n) = t → p.Prime →
    p ∣ 2 ^ padicValNat 2 n + 1 → p % (2 * 2 ^ (2 ^ t)) ≠ 1 → p ≤ C

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → ∃ C : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    padicValNat 2 (padicValNat 2 n) = t → p.Prime →
    p ∣ 2 ^ padicValNat 2 n + 1 → p % (2 * 2 ^ (2 ^ t)) ≠ 1 → p ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1_H2_R1
