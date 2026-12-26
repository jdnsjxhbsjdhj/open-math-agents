import OMAReductions.R_OeisA81091_conjectureA81091_R2

/-!
Split H2 at m = 300.
-/

namespace OMA.R_OeisA81091_conjectureA81091_R2_H2_R1

open Filter Asymptotics OeisA81091

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → ∃ N : ℕ, m ≤ (({p : ℕ | A p}) ∩ Set.Iio N).ncard

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ N : ℕ, m ≤ (({p : ℕ | A p}) ∩ Set.Iio N).ncard

theorem main : H1 → H2 → OMA.R_OeisA81091_conjectureA81091_R2.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_OeisA81091_conjectureA81091_R2_H2_R1
