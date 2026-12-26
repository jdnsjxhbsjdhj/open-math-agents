import OMAReductions.R_oeis_a046927_R1_H1_R1

private def pr (m : ℕ) : Bool := (List.range 71).all fun d => d < 2 || m < d * d || m % d != 0
private lemma ps {m : ℕ} (h : pr m = true) (hm : m < 5041) (h2 : 2 ≤ m) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [pr, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  refine ⟨h2, fun d hd hs hdvd => ?_⟩
  have := Nat.le_sqrt.1 hs
  rcases h d (by nlinarith) with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdvd)

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a046927_R1_H1_R1.H1 := by
  have : ∀ a < 50, ∀ b < 50, 5 < 100 * a + 2 * b + 1 → ∃ q < 140, pr q ∧ pr (100 * a + 2 * b + 1 - 2 * q) ∧ 2 ≤ q ∧ 2 * q + 2 ≤ 100 * a + 2 * b + 1 := by
    decide +kernel
  intro n h o hn
  have o := Nat.odd_iff.1 o
  obtain ⟨q, hq, a, b, c, d⟩ := this (n / 100) (by omega) (n % 100 / 2) (by omega) (by omega)
  exact ⟨_, q, ps b (by omega) (by omega), ps a (by omega) c, by omega⟩
