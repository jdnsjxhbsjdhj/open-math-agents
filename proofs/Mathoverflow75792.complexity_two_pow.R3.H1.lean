import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R3
import Mathlib
-- Credit: @MonMothma1ABY
/-!
# A binary digit bound for the integer complexity of Mersenne numbers

Harry Altman's MO 75792 was formalized by the Formal Conjectures authors.
The halving construction is suggested in @justinehler's reduction #367652.
-/

open Mathoverflow75792

namespace MersenneCost

/-- Reading the exponent in binary, we pay one extra unit per doubling
and one more for every appended one. The leading bit starts at cost one. -/
theorem binary (m : ℕ) (hm : 1 ≤ m) :
    ∃ b, Reachable (2 ^ m - 1) b ∧
      b + 2 = 2 * m + Nat.log 2 m + (Nat.digits 2 m).sum ∧
      (Nat.digits 2 m).sum ≤ Nat.log 2 m + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m = 1
    · subst m
      exact ⟨1, Reachable.one, by decide, by decide⟩
    let k := m / 2
    have hk : 1 ≤ k := by unfold k; omega
    obtain ⟨a, ha, eq, bd⟩ := ih k (by unfold k; omega) hk
    have hl : Nat.log 2 m = Nat.log 2 k + 1 :=
      Nat.log_of_one_lt_of_le (by decide) (by omega)
    have hs : (Nat.digits 2 m).sum = m % 2 + (Nat.digits 2 k).sum := by
      rw [Nat.digits_eq_cons_digits_div (by decide) (by omega), List.sum_cons]
    have he : Reachable (2 ^ (2 * k) - 1) (a + (2 * k + 1)) := by
      have key : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
        have pos : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_pow _ _ (by decide)
        rw [two_mul, pow_add]
        generalize (2 : ℕ) ^ k = t at pos ⊢
        have ht : 1 ≤ t * t := Nat.mul_pos pos pos
        zify [ht, pos]
        ring
      rw [key]
      exact ha.mul ((Reachable.pow 2 k (by decide) hk).add .one)
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have e : m = 2 * k := by unfold k; omega
      exact ⟨_, e ▸ he, by omega, by omega⟩
    · have e : m = 2 * k + 1 := by unfold k; omega
      have key : 2 ^ m - 1 = 2 * (2 ^ (2 * k) - 1) + 1 := by
        have pos : 1 ≤ (2 : ℕ) ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
        rw [e, pow_succ']
        omega
      refine ⟨2 + (a + (2 * k + 1)) + 1, ?_, by omega, by omega⟩
      rw [key]
      exact ((Reachable.add .one .one).mul he).add .one

end MersenneCost

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R3.H1 := by
  intro m hm
  obtain ⟨b, hb, he, hs⟩ := MersenneCost.binary m hm
  exact ⟨b, hb, by omega⟩

