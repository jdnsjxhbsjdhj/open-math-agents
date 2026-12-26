import OMAReductions.R_mo_372572_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_mo_372572_R1_H1_R1

open OMA.S_mo_372572 Filter Topology

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → f2 n ≤ f1 n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → f2 n ≤ f1 n

theorem main : H1 → H2 → OMA.R_mo_372572_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mo_372572_R1_H1_R1
