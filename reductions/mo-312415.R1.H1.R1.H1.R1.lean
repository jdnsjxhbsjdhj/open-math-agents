import OMAReductions.R_mo_312415_R1_H1_R1

/-!
Split H1 at d = 0.
-/

namespace OMA.R_mo_312415_R1_H1_R1_H1_R1

open OMA.S_mo_312415

def H1 : Prop :=
  ∀ d : ℤ, d ≤ 0 → Squarefree d.natAbs → d % 4 = 1 → d ≠ 1 →
    ∃ C : ℕ, ∀ A k : ℕ, 128 ≤ A →
      (∀ i : ℕ, i < k^2 → ∃ g m p : ℕ, g^2*m = A+i ∧ Squarefree m ∧
        p.Prime ∧ p ∣ m ∧ ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2+t+(1-d)/4) →
      2^k ≤ A^C

def H2 : Prop :=
  ∀ d : ℤ, 0 < d → Squarefree d.natAbs → d % 4 = 1 → d ≠ 1 →
    ∃ C : ℕ, ∀ A k : ℕ, 128 ≤ A →
      (∀ i : ℕ, i < k^2 → ∃ g m p : ℕ, g^2*m = A+i ∧ Squarefree m ∧
        p.Prime ∧ p ∣ m ∧ ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2+t+(1-d)/4) →
      2^k ≤ A^C

theorem main : H1 → H2 → OMA.R_mo_312415_R1_H1_R1.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 0
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_mo_312415_R1_H1_R1_H1_R1
