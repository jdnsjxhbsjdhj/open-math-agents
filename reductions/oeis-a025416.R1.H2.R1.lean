import OMAReductions.R_oeis_a025416_R1
import Mathlib

open OMA.S_oeis_a025416

namespace OMA.R_oeis_a025416_R1_H2_R1

/-- Domain compression for `r m`: every ordered four-square representation of `m` lies inside
    `[1, Nat.sqrt m]⁴`. -/
def H1 : Prop :=
  ∀ m : ℕ,
    r m =
      ((Finset.Icc 1 m.sqrt ×ˢ Finset.Icc 1 m.sqrt ×ˢ Finset.Icc 1 m.sqrt ×ˢ Finset.Icc 1 m.sqrt).filter
        (fun x : ℕ × ℕ × ℕ × ℕ =>
          x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
            x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = m)).card

/-- Eventual surjectivity of the `√m`-bounded four-square representation counter. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, K ≤ n → ∃ m : ℕ,
    ((Finset.Icc 1 m.sqrt ×ˢ Finset.Icc 1 m.sqrt ×ˢ Finset.Icc 1 m.sqrt ×ˢ Finset.Icc 1 m.sqrt).filter
      (fun x : ℕ × ℕ × ℕ × ℕ =>
        x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2.1 ∧ x.2.2.1 ≤ x.2.2.2 ∧
          x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = m)).card = n

theorem main : H1 → H2 → OMA.R_oeis_a025416_R1.H2 := by
  intro h1 ⟨K, hK⟩
  refine ⟨K, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ := hK n hn
  exact ⟨m, (h1 m).trans hm⟩

end OMA.R_oeis_a025416_R1_H2_R1
