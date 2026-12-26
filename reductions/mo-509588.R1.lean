import OMAStatements.S_mo_509588
import Mathlib

/-!
A finite Pell search at each prime cutoff.
For a squarefree discriminant, the fundamental solution is unique.
A primitive prime divisor r at exponent j gives j ≤ r + 1 by counting
projective slopes modulo r, as in the Pell argument for Erdős 649.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_509588_R1

open OMA.S_mo_509588

-- The search uses each squarefree divisor of a primorial as a Pell discriminant.
-- The exponent bound is the real Lucas sequence bound used by Luca and Najman.
def H1 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < k ∧
    let p := Nat.nth Nat.Prime k
    ∃ d : ℕ, 1 < d ∧ d ∣ primorial p ∧
      ∃ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a ∧
        ∃ j : ℕ, 0 < j ∧ j ≤ max 6 (p + 1) ∧
          ∃ x t : ℕ, Odd x ∧ 0 < t ∧ (a ^ j).x = (x : ℤ) ∧
            (a ^ j).y = 2 * (t : ℤ) ∧
            primorial p ∣ d * t ^ 2 ∧
            d * t ^ 2 ∣ primorial p ^ (d * t ^ 2)

-- Divisibility in both directions determines the exact set of primes.
def H2 : Prop :=
  ∀ k m : ℕ, 0 < m →
    let P := primorial (Nat.nth Nat.Prime k)
    P ∣ m → m ∣ P ^ m →
      m.primeFactors = (Finset.range (k + 1)).image (Nat.nth Nat.Prime)

theorem main : H1 → H2 → type_of% @OMA.S_mo_509588.main := by
  intro hPell hFactors
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨k, hk, d, hd, _, a, _, j, _, _, x, t, ⟨n, hxn⟩, ht, hx, hy, hl, hu⟩ :=
    hPell (B * (B + 1))
  have heq := (a ^ j).prop_x
  rw [hx, hy, hxn] at heq
  push_cast at heq
  have hm : n * (n + 1) = d * t ^ 2 := by
    exact_mod_cast (show (n : ℤ) * ((n : ℤ) + 1) = (d : ℤ) * (t : ℤ) ^ 2 by
      nlinarith only [heq])
  have hmpos : 0 < d * t ^ 2 := Nat.mul_pos (by omega) (pow_pos ht _)
  have hpn : k ≤ Nat.nth Nat.Prime k := by
    have := Nat.add_two_le_nth_prime k
    omega
  have hlarge : k ≤ n * (n + 1) := by
    rw [hm]
    exact hpn.trans (le_primorial_self.trans (Nat.le_of_dvd hmpos hl))
  refine ⟨n, ⟨k + 1, ?_⟩, ?_⟩
  · rw [hm]
    exact hFactors k _ hmpos hl hu
  · by_contra! hsmall
    have hmul : n * (n + 1) ≤ B * (B + 1) :=
      Nat.mul_le_mul hsmall (Nat.succ_le_succ hsmall)
    omega

end OMA.R_mo_509588_R1
