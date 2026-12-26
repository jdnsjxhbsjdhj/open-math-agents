import OMAReductions.R_oeis_a327701_R1_H2_R1

/-!
Split tail 0 < L at L = 300.
-/

namespace OMA.R_oeis_a327701_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a327701

def H1 : Prop :=
  ∀ L : ℕ, 0 < L → L ≤ 300 → ∀ w : List (ZMod L), (∀ u ∈ w, IsUnit u) → w.length ≤ L^2 →
    ∃ a l : ℕ, 3 ≤ a ∧
      (((List.range' a l).filter fun j => decide (j+2).Prime).map
        fun j => (↑(j+2 : ℕ) : ZMod L)) = w

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → ∀ w : List (ZMod L), (∀ u ∈ w, IsUnit u) → w.length ≤ L^2 →
    ∃ a l : ℕ, 3 ≤ a ∧
      (((List.range' a l).filter fun j => decide (j+2).Prime).map
        fun j => (↑(j+2 : ℕ) : ZMod L)) = w

theorem main : H1 → H2 → OMA.R_oeis_a327701_R1_H2_R1.H2 := by
  intro h1 h2 L hlo
  by_cases hle : L ≤ 300
  · exact h1 L hlo hle
  · exact h2 L (by omega)

end OMA.R_oeis_a327701_R1_H2_R1_H2_R1
