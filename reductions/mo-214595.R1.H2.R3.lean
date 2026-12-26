import OMAReductions.R_mo_214595_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Write r = 3 + 6 * t. A witness fixes the inner exponent modulo m
along t = a + s * j. The outer power then has a fixed proper divisor p.
The bounded witness search allows larger divisors and longer periods than
the earlier periodic sieves for this question. A zero period covers one index.
-/
namespace OMA.R_mo_214595_R1_H2_R3

/-- A modular certificate excludes simultaneous primality along its progression. -/
def H1 : Prop :=
  ∀ t : ℕ, (∃ p k a s m e : ℕ,
    1 < p ∧ p < 10 ^ 9 ∧ p < 10 ^ 2 ^ (3 + min a 1) ∧
    k ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
    a ≤ t ∧ s ∣ t - a ∧ a ≤ s + 5 ∧ s ≤ 10 ^ 9 ∧ e < m ∧ m < p ∧
    (10 ^ m ≡ 1 [MOD p]) ∧ (2 ^ (3 + 6 * a) ≡ e [MOD m]) ∧
    (e * 2 ^ (6 * s) ≡ e [MOD m]) ∧ (10 ^ e + k ≡ 0 [MOD p])) →
  ∃ k ∈ ({1, 3, 7, 9} : Finset ℕ), ¬ (10 ^ 2 ^ (3 + 6 * t) + k).Prime

/-- Finiteness on the indices that survive the bounded divisor sieve. -/
def H2 : Prop :=
  Set.Finite {t : ℕ | ¬ (∃ p k a s m e : ℕ,
    1 < p ∧ p < 10 ^ 9 ∧ p < 10 ^ 2 ^ (3 + min a 1) ∧
    k ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
    a ≤ t ∧ s ∣ t - a ∧ a ≤ s + 5 ∧ s ≤ 10 ^ 9 ∧ e < m ∧ m < p ∧
    (10 ^ m ≡ 1 [MOD p]) ∧ (2 ^ (3 + 6 * a) ≡ e [MOD m]) ∧
    (e * 2 ^ (6 * s) ≡ e [MOD m]) ∧ (10 ^ e + k ≡ 0 [MOD p])) ∧
    ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ (3 + 6 * t) + k).Prime}

theorem main : H1 → H2 → OMA.R_mo_214595_R1.H2 := by
  intro hcover hfinite
  refine (hfinite.image (fun t : ℕ => 3 + 6 * t)).subset ?_
  intro r hr
  change r % 6 = 3 ∧ ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ r + k).Prime at hr
  obtain ⟨hr, hprime⟩ := hr
  have ht : 3 + 6 * (r / 6) = r := by omega
  have hprime' : ∀ k ∈ ({1, 3, 7, 9} : Finset ℕ), (10 ^ 2 ^ (3 + 6 * (r / 6)) + k).Prime := by
    simpa only [ht] using hprime
  refine ⟨r / 6, ⟨?_, hprime'⟩, ht⟩
  intro hc
  obtain ⟨k, hk, hnot⟩ := hcover (r / 6) hc
  exact hnot (hprime' k hk)

end OMA.R_mo_214595_R1_H2_R3
