import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R2_H2_R1

-- Credit: @qwe75983

/-!
# A single endpoint for the bounded Leinster condition

The example with m = 15128 comes from the R2 reduction by @AdamOl135.
The same endpoint works for every lower bound in this step.
-/

namespace LeinsterBound

open ArithmeticFunction

theorem prime_sigma {p : ℕ} (hp : p.Prime) : sigma 1 p = 1 + p := by
  rw [sigma_apply, hp.divisors, Finset.sum_insert (by simp [Ne.symm hp.ne_one])]
  simp

theorem endpoint_value : sigma 1 15128 = 29760 := by
  have mult := isMultiplicative_sigma (k := 1)
  rw [show 15128 = 8 * 31 * 61 by decide,
    mult.map_mul_of_coprime (show Nat.Coprime (8 * 31) 61 by decide),
    mult.map_mul_of_coprime (show Nat.Coprime 8 31 by decide),
    prime_sigma (show Nat.Prime 31 by decide), prime_sigma (show Nat.Prime 61 by decide),
    sigma_apply]
  decide +kernel

theorem range_witness {N : ℕ} (h : N ≤ 907680) :
    ∃ p m : ℕ, 5 ≤ p ∧ p.Prime ∧ 1 ≤ m ∧ N ≤ p * (p ^ 2 - 1) / 2 * m ∧
      (p * (p ^ 2 - 1) / 2 + 1) * sigma 1 m = 2 * (p * (p ^ 2 - 1) / 2) * m := by
  refine ⟨5, 15128, le_rfl, by decide, by decide, h, ?_⟩
  rw [endpoint_value]
  decide

end LeinsterBound

theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2_H2_R1.H1 :=
  fun _ h => LeinsterBound.range_witness (le_trans h (by decide))
