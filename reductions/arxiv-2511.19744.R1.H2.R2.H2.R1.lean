import OMAReductions.R_arxiv_2511_19744_R1_H2_R2

/-!
Split H2 at number = 300.
-/

namespace OMA.R_arxiv_2511_19744_R1_H2_R2_H2_R1

open OMA.S_arxiv_2511_19744 OMA.R_arxiv_2511_19744_R1

def H1 : Prop :=
  ∀ number missing : ℕ, number ≤ 300 → 10 ^ 100 < number → 273 ∣ number → 5 ∣ number →
    IsTodaPrime 273 missing → ¬ missing ∣ number →
    (∀ prime : ℕ, IsTodaPrime (Nat.gcd (273 * 5 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) number) prime →
      prime ≠ missing → prime ∣ number) → ∃ extra : ℕ, extra ≠ missing ∧ IsTodaPrime number extra

def H2 : Prop :=
  ∀ number missing : ℕ, 300 < number → 10 ^ 100 < number → 273 ∣ number → 5 ∣ number →
    IsTodaPrime 273 missing → ¬ missing ∣ number →
    (∀ prime : ℕ, IsTodaPrime (Nat.gcd (273 * 5 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) number) prime →
      prime ≠ missing → prime ∣ number) → ∃ extra : ℕ, extra ≠ missing ∧ IsTodaPrime number extra

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H2_R2.H2 := by
  intro h1 h2 number missing
  by_cases hle : number ≤ 300
  · exact h1 number missing hle
  · exact h2 number missing (by omega)

end OMA.R_arxiv_2511_19744_R1_H2_R2_H2_R1
