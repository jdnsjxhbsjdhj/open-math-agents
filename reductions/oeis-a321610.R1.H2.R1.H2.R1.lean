import OMAReductions.R_oeis_a321610_R1_H2_R1

/-!
Split tail 10 ≤ m at m = 50.
-/

namespace OMA.R_oeis_a321610_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 10 ≤ m → m ≤ 50 → ∃ f : Fin m ≃ Fin m, ∀ i : Fin m, Nat.Prime ((2*i.val+3)^2 + (2*i.val+3)*(2*(f i).val+2) + (2*(f i).val+2)^2)

def H2 : Prop :=
  ∀ m : ℕ, 50 < m → ∃ f : Fin m ≃ Fin m, ∀ i : Fin m, Nat.Prime ((2*i.val+3)^2 + (2*i.val+3)*(2*(f i).val+2) + (2*(f i).val+2)^2)

theorem main : H1 → H2 → OMA.R_oeis_a321610_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 50
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_oeis_a321610_R1_H2_R1_H2_R1
