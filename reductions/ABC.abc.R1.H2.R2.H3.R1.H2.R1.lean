import OMAReductions.R_ABC_abc_R1_H2_R2_H3_R1

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_ABC_abc_R1_H2_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → Summable (fun t : {t : ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.1 ∧ t.1.Coprime t.2.1 ∧
        t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2} =>
      ((t.val.2.2 : ℝ) ^ 2) ^ (m + 1) /
        (ABC.radical (t.val.1 * t.val.2.1 * t.val.2.2) : ℝ) ^ (m + 2))

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Summable (fun t : {t : ℕ × ℕ × ℕ // 0 < t.1 ∧ 0 < t.2.1 ∧ t.1.Coprime t.2.1 ∧
        t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2} =>
      ((t.val.2.2 : ℝ) ^ 2) ^ (m + 1) /
        (ABC.radical (t.val.1 * t.val.2.1 * t.val.2.2) : ℝ) ^ (m + 2))

theorem main : H1 → H2 → OMA.R_ABC_abc_R1_H2_R2_H3_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_ABC_abc_R1_H2_R2_H3_R1_H2_R1
