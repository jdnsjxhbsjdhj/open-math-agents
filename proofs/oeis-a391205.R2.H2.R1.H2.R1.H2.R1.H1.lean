import OMAReductions.R_oeis_a391205_R2_H2_R1_H2_R1_H2_R1

-- Credit: @gaogentleman-beep
-- Uniform exponent bound on the entire finite interval, without the
-- two-, three- or four-digit sparsity conditions of this branch.

namespace DecimalPowers

/-- Look through at most k digits, starting at the units digit. -/
private def scan : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, x => x % 10 == 7 || scan k (x / 10)

private lemma scan_sound (k x : ℕ) (h : scan k x = true) : 7 ∈ Nat.digits 10 x := by
  induction k generalizing x with
  | zero => simp [scan] at h
  | succ k ih =>
    simp only [scan, Bool.or_eq_true, beq_iff_eq] at h
    by_cases hx : x = 0
    · subst x
      have no : 7 ∉ Nat.digits 10 0 := by simp
      exact (no (ih 0 (by simpa using h))).elim
    rw [Nat.digits_eq_cons_digits_div (by decide) hx, List.mem_cons]
    exact h.imp Eq.symm (ih _)

/- A positive exponent at most eight suffices for every eligible units
digit, including the two- and three-nonzero-digit cases. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem upper_eight (m : ℕ) (lo : 10 ≤ m) (hi : m ≤ 310) (unit : m % 10 ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧ 7 ∈ Nat.digits 10 (m ^ k) := by
  have cert : (List.range 311).all (fun n =>
      decide (n < 10) || decide (n % 10 = 0) ||
      (List.range 8).any (fun i => scan 20 (n ^ (i + 1)))) = true := by
    decide +kernel
  have h := List.all_eq_true.mp cert m (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at h
  rcases h with (h | h) | ⟨i, hi, hit⟩
  · omega
  · contradiction
  · exact ⟨i + 1, by omega, by omega, scan_sound 20 _ hit⟩

end DecimalPowers

theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi unit _ _ _ _ _ _
  obtain ⟨k, _, hk, hit⟩ := DecimalPowers.upper_eight m lo hi unit
  exact ⟨k, by omega, hit⟩
