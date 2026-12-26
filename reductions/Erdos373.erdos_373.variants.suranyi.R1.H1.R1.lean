import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1

def H1 : Prop :=
  ∀ a b : ℕ, a ≤ 300 → 32 < b → b ≤ a → (2 * a + 3) ^ 2 ≠ 4 * b.factorial + 1

def H2 : Prop :=
  ∀ a b : ℕ, 300 < a → 32 < b → b ≤ a → (2 * a + 3) ^ 2 ≠ 4 * b.factorial + 1

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_suranyi_R1.H1 := by
  intro h1 h2 a b
  by_cases hle : a ≤ 300
  · exact h1 a b hle
  · exact h2 a b (by omega)

end OMA.R_Erdos373_erdos_373_variants_suranyi_R1_H1_R1
