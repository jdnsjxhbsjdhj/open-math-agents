import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H2_R1

/-!
Split H1 interval 4096 < t at t = 5096.
-/

namespace OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ t : ℕ, 4096 < t → t ≤ 5096 → ¬ 1892891 ∣ t →
    (60*t+1).Prime → (30*t+1).Prime → (20*t+1).Prime →
    (∀ b ∈ ([7,11,13,31,61] : List ℕ), ¬ b ∣ t →
      ∃ es : List ℕ, es.length = b-2 ∧ (es.map (b ^ ·)).sum = 60*t-1) →
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 60*t ∧ p ≤ (p.digits (60*t-1)).sum

def H2 : Prop :=
  ∀ t : ℕ, 5096 < t → ¬ 1892891 ∣ t →
    (60*t+1).Prime → (30*t+1).Prime → (20*t+1).Prime →
    (∀ b ∈ ([7,11,13,31,61] : List ℕ), ¬ b ∣ t →
      ∃ es : List ℕ, es.length = b-2 ∧ (es.map (b ^ ·)).sum = 60*t-1) →
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 60*t ∧ p ≤ (p.digits (60*t-1)).sum

theorem main : H1 → H2 → OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 5096
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_OeisA195441_conjecture_R1_H2_R1_H2_R1_H1_R1
