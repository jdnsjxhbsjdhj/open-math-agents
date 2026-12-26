import OMAReductions.R_oeis_a159825_R2
import Mathlib

/-!
# Factorial scaling and a rational test for the exponential tower
Credit: @Zihanbubu. Source: https://oeis.org/A159825.
This is the irrationality branch of the R2 reduction by @teamwong111.

Approximate each exponential by its Taylor polynomial through degree
2n. The analytic estimate only needs an absolute error below 1/8
after multiplying by n factorial. The remaining arithmetic question
involves finite sums in Q alone. It suffices to separate their scaled
values from integers along any unbounded subsequence.
-/

namespace OMA.R_oeis_a159825_R2_H1_R1
open Filter Finset OMA.S_oeis_a159825
open scoped Topology

def H1 : Prop :=
  ∀ q : ℚ, ∀ n : ℕ, q.den ≤ n → ∃ z : ℤ, (n.factorial : ℝ) * (q : ℝ) = z

def H2 : Prop :=
  let P := fun (n : ℕ) (x : ℚ) => ∑ j ∈ range (2*n+1), x^j / (j.factorial : ℚ)
  ∀ᶠ n : ℕ in atTop,
    |(n.factorial : ℝ) * (P n (P n (P n 1)) : ℝ) -
      n.factorial * Real.exp (Real.exp (Real.exp 1))| < 1/8

def H3 : Prop :=
  let P := fun (n : ℕ) (x : ℚ) => ∑ j ∈ range (2*n+1), x^j / (j.factorial : ℚ)
  ∀ N : ℕ, ∃ n ≥ N, ∀ z : ℤ,
    (1:ℚ)/8 ≤ |(n.factorial : ℚ) * P n (P n (P n 1)) - z|

theorem main : H1 → H2 → H3 → OMA.R_oeis_a159825_R2.H1 := by
  intro clearDen approx sep
  change Irrational (Real.exp (Real.exp (Real.exp 1)))
  intro h
  obtain ⟨q,hq⟩ := h
  let P := fun (n : ℕ) (x : ℚ) => ∑ j ∈ range (2*n+1), x^j / (j.factorial : ℚ)
  obtain ⟨N,hN⟩ := eventually_atTop.1 approx
  obtain ⟨n,hn,hsep⟩ := sep (max N q.den)
  obtain ⟨z,hz⟩ := clearDen q n (le_of_max_le_right hn)
  have e := hN n (le_of_max_le_left hn)
  rw [← hq,hz] at e
  have mono : Monotone (fun r : ℚ => (r : ℝ)) := by
    intro a b h
    change (a : ℝ) ≤ (b : ℝ)
    exact_mod_cast h
  have u := mono (show (1:ℚ)/8 ≤ |(n.factorial : ℚ) * P n (P n (P n 1)) - z| from hsep z)
  push_cast at u
  exact (not_lt_of_ge u) e

end OMA.R_oeis_a159825_R2_H1_R1
