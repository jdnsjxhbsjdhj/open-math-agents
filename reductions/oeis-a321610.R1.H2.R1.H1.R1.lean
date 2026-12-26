import OMAReductions.R_oeis_a321610_R1_H2_R1

/-!
Split H1 interval 11 ≤ m at m = 311.
-/

namespace OMA.R_oeis_a321610_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, 11 ≤ m → m ≤ 311 → ∃ f : Fin m ≃ Fin m, ∀ i : Fin m,
    Nat.Prime ((2*i.val+1)^2 + (2*i.val+1)*(2*(f i).val+2) + (2*(f i).val+2)^2)

def H2 : Prop :=
  ∀ m : ℕ, 311 < m → ∃ f : Fin m ≃ Fin m, ∀ i : Fin m,
    Nat.Prime ((2*i.val+1)^2 + (2*i.val+1)*(2*(f i).val+2) + (2*(f i).val+2)^2)

theorem main : H1 → H2 → OMA.R_oeis_a321610_R1_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 311
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a321610_R1_H2_R1_H1_R1
