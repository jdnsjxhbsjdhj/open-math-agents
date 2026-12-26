import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H2_R1

open OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2 hiding H1 H2 main
open OMA.S_wp_erdos_mollin_walsh_conjecture

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → Squarefree d → ¬d.Prime → d%8=7 →
    d ≠ 209991 → d ≠ 4099215 → d ≠ 117477414815 →
    (∀ c : Pell.Solution₁ (d:ℤ), (d:ℤ) ∣ c.y) →
    (∃ c : Pell.Solution₁ (d:ℤ), ¬(2:ℤ) ∣ c.y) →
    ∃ b : Pell.Solution₁ (d:ℤ), 0<b.x ∧ 0<b.y ∧ ¬(2:ℤ) ∣ b.y ∧
      ((IsSquare b.x.toNat ∧ ∀ c : Pell.Solution₁ (d:ℤ), b.y ∣ c.y) ∨
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p:ℤ) ∣ b.x ∧ ¬(p:ℤ)^2 ∣ b.x ∧
          ∀ q : ℕ, q.Prime → Odd q → q ∣ (p+1)/4 →
            ∀ c : Pell.Solution₁ (d:ℤ), 0<c.x → 0<c.y → c.y<b.y → (c^q).x ≠ b.x)

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → Squarefree d → ¬d.Prime → d%8=7 →
    d ≠ 209991 → d ≠ 4099215 → d ≠ 117477414815 →
    (∀ c : Pell.Solution₁ (d:ℤ), (d:ℤ) ∣ c.y) →
    (∃ c : Pell.Solution₁ (d:ℤ), ¬(2:ℤ) ∣ c.y) →
    ∃ b : Pell.Solution₁ (d:ℤ), 0<b.x ∧ 0<b.y ∧ ¬(2:ℤ) ∣ b.y ∧
      ((IsSquare b.x.toNat ∧ ∀ c : Pell.Solution₁ (d:ℤ), b.y ∣ c.y) ∨
        ∃ p : ℕ, p.Prime ∧ Odd p ∧ (p:ℤ) ∣ b.x ∧ ¬(p:ℤ)^2 ∣ b.x ∧
          ∀ q : ℕ, q.Prime → Odd q → q ∣ (p+1)/4 →
            ∀ c : Pell.Solution₁ (d:ℤ), 0<c.x → 0<c.y → c.y<b.y → (c^q).x ≠ b.x)

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H1_R2_H2_R1_H2_R1
