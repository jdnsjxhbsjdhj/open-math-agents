import OMAReductions.R_oeis_a065714_R1
import Mathlib
namespace OMA.R_oeis_a065714_R1_H3_R1

open OMA.S_oeis_a065714
def H1 : Prop := ∀ x : ℕ, x < I.length → a (I.getD x 0) = x
def H2 : Prop := ∀ x : ℕ, x < I.length → ∀ n : ℕ, a n = x → n ≤ I.getD x 0
theorem main : H1 → H2 → OMA.R_oeis_a065714_R1.H3 := by
  intro h1 h2 x hx
  exact ⟨h1 x hx, h2 x hx⟩
end OMA.R_oeis_a065714_R1_H3_R1
