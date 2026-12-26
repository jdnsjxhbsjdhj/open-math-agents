import OMAReductions.R_oeis_a212320_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a212320_R1_H2_R1_H1_R1

open OMA.S_oeis_a212320 (pr)
open Polynomial

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 1000 < p → p % 4 = 1 → p % 5 = 2 →
    IsSquare (p : ZMod 23) → (∀ x : ZMod p, x ^ 3 - x ≠ 1) →
    ¬ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Ioo 1 p)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 1000 < p → p % 4 = 1 → p % 5 = 2 →
    IsSquare (p : ZMod 23) → (∀ x : ZMod p, x ^ 3 - x ≠ 1) →
    ¬ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Ioo 1 p)

theorem main : H1 → H2 → OMA.R_oeis_a212320_R1_H2_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a212320_R1_H2_R1_H1_R1
