import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3

/-!
Split H2 at N = 300.
-/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ n > N, ∃ k : ℕ, (fun m : ℤ => 3 * m / 2)^[k] (3 ^ n / 2 ^ (n + 1) + 1) % 4 = 1

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ n > N, ∃ k : ℕ, (fun m : ℤ => 3 * m / 2)^[k] (3 ^ n / 2 ^ (n + 1) + 1) % 4 = 1

theorem main : H1 → H2 → OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1
