import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1_H2_R1

open Filter Real

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ∀ᶠ N : ℕ in atTop, ∀ S : Finset (ℕ × ℕ),
    S ⊆ (Finset.Icc 1 (2*N)).product (Finset.Icc 1 (2*N)) →
    (N : ℝ)^2 ≤ S.card →
    ∃ x y d : ℕ, 0 < d ∧ ∀ i ≤ m, (x+i*d,y) ∈ S ∧ (x,y+i*d) ∈ S

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∀ᶠ N : ℕ in atTop, ∀ S : Finset (ℕ × ℕ),
    S ⊆ (Finset.Icc 1 (2*N)).product (Finset.Icc 1 (2*N)) →
    (N : ℝ)^2 ≤ S.card →
    ∃ x y d : ℕ, 0 < d ∧ ∀ i ≤ m, (x+i*d,y) ∈ S ∧ (x,y+i*d) ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R2_H2_R1_H1_R1_H2_R1
