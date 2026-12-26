import OMAReductions.R_oeis_a109730_R1

-- Step oeis-a109730.R1.H2
-- Credit: @qwe75983

private def qualifies (n : ℕ) : Prop :=
  let s := ∑ e ∈ n.properDivisors, e
  n < s ∧ Even (s - n) ∧ (s - n) / 2 ∈ n.properDivisors

-- Multiplying a perfect number d by a coprime prime gives half-excess d.
private lemma perfect_times_prime {d p : ℕ} (hd : 0 < d)
    (hs : (∑ e ∈ d.divisors, e) = 2 * d) (hp : p.Prime) (hc : d.Coprime p) :
    qualifies (d * p) := by
  unfold qualifies
  have ht : (∑ e ∈ (d * p).divisors, e) = 2 * d * (1 + p) := by
    rw [hc.sum_divisors_mul, hs, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, mul_add, mul_one, mul_assoc] at ht
  have hlt : d < d * p := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hd
  dsimp only
  refine ⟨by omega, ⟨d, by omega⟩, ?_⟩
  rw [show ((∑ e ∈ (d * p).properDivisors, e) - d * p) / 2 = d by omega]
  exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, hlt⟩

theorem OMA.solution : OMA.R_oeis_a109730_R1.H2 := by
  change ∀ M : ℕ, 10000 ≤ M → M < 1000000 →
    ∃ k : ℕ, M < k ∧ qualifies k ∧ qualifies (k + 2)
  intro M _ h
  exact ⟨1001082, h.trans (by decide),
    perfect_times_prime (d := 6) (p := 166847) (by decide) (by decide) (by norm_num) (by decide),
    perfect_times_prime (d := 28) (p := 35753) (by decide) (by decide) (by norm_num) (by decide)⟩
