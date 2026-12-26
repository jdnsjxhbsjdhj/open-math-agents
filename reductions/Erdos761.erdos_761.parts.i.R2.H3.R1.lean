import OMAReductions.R_Erdos761_erdos_761_parts_i_R2

/-!
Split H3 interval 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos761_erdos_761_parts_i_R2_H3_R1

open Erdos761
open scoped ENat
open Erdos761
open scoped ENat

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ Erdos761.dichromaticNumber G

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∀ w : ℕ, ∃ m : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree w →
    (m : ℕ∞) ≤ G.chromaticNumber → (k : ℕ∞) ≤ Erdos761.dichromaticNumber G

theorem main : H1 → H2 → OMA.R_Erdos761_erdos_761_parts_i_R2.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos761_erdos_761_parts_i_R2_H3_R1
