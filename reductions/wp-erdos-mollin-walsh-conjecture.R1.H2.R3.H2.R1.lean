import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3

/-!
Split H2 at j = 300.
-/

namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3_H2_R1

open Pell.Solution₁ OMA.S_wp_erdos_mollin_walsh_conjecture

def H1 : Prop :=
  ∀ j : ℕ, j ≤ 300 → 63099718248586895676354911 ∣ 2*j+1 →
    ¬ Powerful ((Pell.Solution₁.mk (d := 7) 8 3 (by norm_num))^(2*j+1)).x.toNat

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → 63099718248586895676354911 ∣ 2*j+1 →
    ¬ Powerful ((Pell.Solution₁.mk (d := 7) 8 3 (by norm_num))^(2*j+1)).x.toNat

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3.H2 := by
  intro h1 h2 j
  by_cases hle : j ≤ 300
  · exact h1 j hle
  · exact h2 j (by omega)

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3_H2_R1
