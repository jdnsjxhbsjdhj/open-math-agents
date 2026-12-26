import OMAReductions.R_oeis_a137996_R1_H1_R1_H2_R2

/-!
Split H1 interval 8000 < n at n = 9000.
-/

namespace OMA.R_oeis_a137996_R1_H1_R1_H2_R2_H1_R1

open scoped Classical
open OMA.S_oeis_a137996

def H1 : Prop :=
  ∀ n : ℕ, 8000 < n → n ≤ 9000 → Even n → 3 ∣ n → (∀ k : ℕ, k*(k+1)/2 ≠ n) →
    ∃ y : ℕ, 8*n ≤ 9*y^2 ∧ y + n.sqrt.sqrt/3 ≤ n.sqrt ∧
      ((Finset.Ioc y n.sqrt).filter fun q => q.Prime ∧
        ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD q]).card <
      ((Finset.range (n+1)).filter fun i =>
        2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac).card

def H2 : Prop :=
  ∀ n : ℕ, 9000 < n → Even n → 3 ∣ n → (∀ k : ℕ, k*(k+1)/2 ≠ n) →
    ∃ y : ℕ, 8*n ≤ 9*y^2 ∧ y + n.sqrt.sqrt/3 ≤ n.sqrt ∧
      ((Finset.Ioc y n.sqrt).filter fun q => q.Prime ∧
        ∃ x : ℕ, 8*n+1 ≡ x^2 [MOD q]).card <
      ((Finset.range (n+1)).filter fun i =>
        2 ≤ n-i*(i+1)/2 ∧ y < (n-i*(i+1)/2).minFac).card

theorem main : H1 → H2 → OMA.R_oeis_a137996_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 9000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a137996_R1_H1_R1_H2_R2_H1_R1
