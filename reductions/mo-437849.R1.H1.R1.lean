import OMAReductions.R_mo_437849_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Divisor of given order in short intervals: the step H1 in cubic coordinates.

Write m = k ^ 3 + r with 0 <= r <= 3 k ^ 2 + 3 k + 1 and d = k + a with 1 <= a <= k.
Since k is congruent to -a modulo k + a, the number k ^ 3 is congruent to -a ^ 3, so
k + a divides m + t exactly when k + a divides r + t - a ^ 3. The window is weakened from
(Nat.log 3 m) ^ 2 to (Nat.log 3 (k ^ 3)) ^ 2, which depends only on k.

* H1 is the arithmetic core: for large k and every r below the top edge, some a in [1, k]
  makes (a ^ 3 - r) mod (k + a) at most (Nat.log 3 (k ^ 3)) ^ 2. This is the open part.
* H2 is the top edge r > 3 k ^ 2 + 3 k + 1 - L: the divisor k + 1 works, since
  1 - r is congruent to 3 k ^ 2 + 3 k + 1 - r modulo k + 1.
-/

namespace OMA.R_mo_437849_R1_H1_R1

/-- The open core in cubic coordinates, below the top edge. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K, ∀ r : ℕ, r + (Nat.log 3 (k ^ 3)) ^ 2 ≤ 3 * k ^ 2 + 3 * k + 1 →
  ∃ a t : ℕ, 1 ≤ a ∧ a ≤ k ∧ t ≤ (Nat.log 3 (k ^ 3)) ^ 2 ∧
    ((k + a : ℕ) : ℤ) ∣ (r : ℤ) + (t : ℤ) - (a : ℤ) ^ 3

/-- The top edge, where the divisor k + 1 already works. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ, r ≤ 3 * k ^ 2 + 3 * k + 1 →
  3 * k ^ 2 + 3 * k + 1 < r + (Nat.log 3 (k ^ 3)) ^ 2 →
  ∃ a t : ℕ, 1 ≤ a ∧ a ≤ k ∧ t ≤ (Nat.log 3 (k ^ 3)) ^ 2 ∧
    ((k + a : ℕ) : ℤ) ∣ (r : ℤ) + (t : ℤ) - (a : ℤ) ^ 3

theorem main : H1 → H2 → OMA.R_mo_437849_R1.H1 := by
  rintro ⟨K, core⟩ edge
  refine ⟨max K 1, fun k hk m hlo hhi => ?_⟩
  have hK : K ≤ k := le_trans (le_max_left _ _) hk
  have h1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨r, rfl⟩ : ∃ r, m = k ^ 3 + r := ⟨m - k ^ 3, (Nat.add_sub_cancel' hlo).symm⟩
  have hexp : (k + 1) ^ 3 = k ^ 3 + (3 * k ^ 2 + 3 * k + 1) := by ring
  have hr : r ≤ 3 * k ^ 2 + 3 * k + 1 := by
    rw [hexp] at hhi
    exact Nat.le_of_add_le_add_left hhi
  have hex : ∃ a t : ℕ, 1 ≤ a ∧ a ≤ k ∧ t ≤ (Nat.log 3 (k ^ 3)) ^ 2 ∧
      ((k + a : ℕ) : ℤ) ∣ (r : ℤ) + (t : ℤ) - (a : ℤ) ^ 3 := by
    rcases le_or_gt (r + (Nat.log 3 (k ^ 3)) ^ 2) (3 * k ^ 2 + 3 * k + 1) with h | h
    · exact core k hK r h
    · exact edge k h1 r hr h
  obtain ⟨a, t, ha1, hak, ht, hd⟩ := hex
  have hlog : Nat.log 3 (k ^ 3) ≤ Nat.log 3 (k ^ 3 + r) := Nat.log_mono_right hlo
  refine ⟨k + a, t, by omega, by omega, le_trans ht (Nat.pow_le_pow_left hlog 2), ?_⟩
  have hsum : ((k + a : ℕ) : ℤ) ∣ (k : ℤ) ^ 3 + (a : ℤ) ^ 3 :=
    ⟨(k : ℤ) ^ 2 - (k : ℤ) * a + (a : ℤ) ^ 2, by push_cast; ring⟩
  have htot := dvd_add hd hsum
  have heq : (r : ℤ) + (t : ℤ) - (a : ℤ) ^ 3 + ((k : ℤ) ^ 3 + (a : ℤ) ^ 3)
      = ((k ^ 3 + r + t : ℕ) : ℤ) := by push_cast; ring
  rw [heq] at htot
  exact Int.natCast_dvd_natCast.mp htot

end OMA.R_mo_437849_R1_H1_R1
