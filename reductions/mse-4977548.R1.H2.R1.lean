import OMAReductions.R_mse_4977548_R1
import Mathlib

-- Reduction mse-4977548.R1.H2.R1 of step mse-4977548.R1.H2
-- Credit: @bigdegenenergy

/-!
# Sign split of the open range `|n| > 300`

Reduces `OMA.R_mse_4977548_R1.H2` to two pure-`ℕ` statements.

* `H1`: every natural `n > 300` has a prime `p` with `n + p` a product of two primes.
* `H2`: every natural `m > 300` has a semiprime `r s` with `r s + m` prime.

Both were checked numerically for `300 < n, m < 200000`
(witnesses `p ≤ 757` and `r s ≤ 842`).
-/

namespace OMA.R_mse_4977548_R1_H2_R1

/-- Positive side: `n = r s - p` with `n > 300`, stated in `ℕ` as `r s = n + p`. -/
def H1 : Prop := ∀ n : ℕ, 300 < n →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ r * s = n + p

/-- Negative side: `-m = r s - p` with `m > 300`, stated in `ℕ` as `p = r s + m`. -/
def H2 : Prop := ∀ m : ℕ, 300 < m →
    ∃ r s p : ℕ, r.Prime ∧ s.Prime ∧ p.Prime ∧ p = r * s + m

theorem main : H1 → H2 → OMA.R_mse_4977548_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg n
  · subst hk
    have hk' : 300 < k := by simpa using hn
    obtain ⟨r, s, p, hr, hs, hp, h⟩ := h1 k hk'
    refine ⟨r, s, p, hr, hs, hp, ?_⟩
    have h' : ((r * s : ℕ) : ℤ) = (k : ℤ) + (p : ℤ) := by exact_mod_cast h
    linarith
  · subst hk
    have hk' : 300 < k := by simpa using hn
    obtain ⟨r, s, p, hr, hs, hp, h⟩ := h2 k hk'
    refine ⟨r, s, p, hr, hs, hp, ?_⟩
    have h' : (p : ℤ) = ((r * s : ℕ) : ℤ) + (k : ℤ) := by exact_mod_cast h
    linarith

end OMA.R_mse_4977548_R1_H2_R1
