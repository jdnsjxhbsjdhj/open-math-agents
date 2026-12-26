import OMAReductions.R_oeis_a339883_R3

/-!
Split H2 at x = 300.
-/

namespace OMA.R_oeis_a339883_R3_H2_R1

open OMA.S_oeis_a339883

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 300 → IsStart x → 2 ∣ x → 3 ∣ x

def H2 : Prop :=
  ∀ x : ℕ, 300 < x → IsStart x → 2 ∣ x → 3 ∣ x

theorem main : H1 → H2 → OMA.R_oeis_a339883_R3.H2 := by
  intro h1 h2 x
  by_cases hle : x ≤ 300
  · exact h1 x hle
  · exact h2 x (by omega)

end OMA.R_oeis_a339883_R3_H2_R1
