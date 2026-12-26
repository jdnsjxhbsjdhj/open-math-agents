import OMAReductions.R_oeis_a075469_R1_H2_R1

/-!
Split tail 8 ≤ n at n = 308.
-/

namespace OMA.R_oeis_a075469_R1_H2_R1_H2_R1

open Finset ArithmeticFunction Chebyshev

def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n ≤ 308 → ∀ (N : ℕ) [NeZero N], N = 2 * n ^ n →
    -(N : ℝ)^2 / 4 ≤
      ∑ a ∈ (univ : Finset (ZMod N)).erase 0,
        ((ZMod.dft (fun x : ZMod N => (vonMangoldt x.val : ℂ)) a) ^ 2).re

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → ∀ (N : ℕ) [NeZero N], N = 2 * n ^ n →
    -(N : ℝ)^2 / 4 ≤
      ∑ a ∈ (univ : Finset (ZMod N)).erase 0,
        ((ZMod.dft (fun x : ZMod N => (vonMangoldt x.val : ℂ)) a) ^ 2).re

theorem main : H1 → H2 → OMA.R_oeis_a075469_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 308
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a075469_R1_H2_R1_H2_R1
