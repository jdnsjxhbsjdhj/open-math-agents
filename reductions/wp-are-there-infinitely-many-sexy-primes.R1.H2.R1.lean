import OMAReductions.R_wp_are_there_infinitely_many_sexy_primes_R1

-- Reduction wp-are-there-infinitely-many-sexy-primes.R1.H2.R1 of step wp-are-there-infinitely-many-sexy-primes.R1.H2
-- Credit: @tylerdegroff

namespace OMA.R_wp_are_there_infinitely_many_sexy_primes_R1_H2_R1

open Filter Finset ArithmeticFunction

/-- Upper bound for the unweighted complementary divisor sum. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop,
    (∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
      (moebius (n + 6) : ℝ) * Real.log (n + 6 : ℕ) *
      (∑ e ∈ (n + 6).divisors.filter (fun e => e * ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊ < n + 6),
        (moebius e : ℝ))) ≤ (N : ℝ) / 2

/-- Lower bound for the logarithmically weighted complementary divisor sum. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, -(N : ℝ) / 2 ≤
    ∑ n ∈ range (N + 1), (if n.Prime then Real.log n else 0) *
      (moebius (n + 6) : ℝ) *
      (∑ e ∈ (n + 6).divisors.filter (fun e => e * ⌊Real.sqrt N / (Real.log N) ^ 20⌋₊ < n + 6),
        (moebius e : ℝ) * Real.log e)

lemma sign_transfer {m e : ℕ} (sq : Squarefree m) (he : e ∣ m) :
    (moebius (m / e) : ℝ) = (moebius m : ℝ) * (moebius e : ℝ) := by
  have prod : m / e * e = m := Nat.div_mul_cancel he
  have cop := Nat.coprime_of_squarefree_mul (show Squarefree (m / e * e) by rwa [prod])
  have eq := isMultiplicative_moebius.map_mul_of_coprime cop
  rw [prod] at eq
  have sqe := moebius_sq_eq_one_of_squarefree (sq.squarefree_of_dvd he)
  have h : moebius (m / e) = moebius m * moebius e := by
    rw [eq, mul_assoc, ← pow_two, sqe, mul_one]
  exact_mod_cast h

lemma switch (n m D : ℕ) :
    (if n.Prime ∧ Squarefree m then Real.log n else 0) *
      (-∑ d ∈ m.divisors.filter (fun d => ¬ d ≤ D), (moebius d : ℝ) * Real.log d) =
    (if n.Prime then Real.log n else 0) * (moebius m : ℝ) *
      (∑ e ∈ m.divisors.filter (fun e => e * D < m), (moebius e : ℝ) * Real.log e) -
    (if n.Prime then Real.log n else 0) * (moebius m : ℝ) * Real.log m *
      (∑ e ∈ m.divisors.filter (fun e => e * D < m), (moebius e : ℝ)) := by
  by_cases sq : Squarefree m
  · simp only [sq, and_true, sum_filter, mul_neg, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib]
    rw [← Nat.sum_div_divisors m (fun d => -((if n.Prime then Real.log n else 0) *
      (if ¬ d ≤ D then (moebius d : ℝ) * Real.log d else 0)))]
    apply sum_congr rfl
    intro e he
    have dvd := Nat.dvd_of_mem_divisors he
    have pos := Nat.pos_of_mem_divisors he
    have prod := Nat.mul_div_cancel' dvd
    have test : (¬ m / e ≤ D) ↔ e * D < m := by
      rw [not_le, ← Nat.mul_lt_mul_left pos, prod]
    simp only [test]
    by_cases h : e * D < m
    · have qpos : 0 < m / e := Nat.div_pos (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2) dvd) pos
      have logs : Real.log m = Real.log e + Real.log (m / e : ℕ) := by
        have cast : (m : ℝ) = (e : ℝ) * ((m / e : ℕ) : ℝ) := by exact_mod_cast prod.symm
        rw [cast, Real.log_mul (by positivity) (by positivity)]
      simp only [if_pos h, sign_transfer sq dvd, logs]
      ring
    · simp [h]
  · simp [sq, moebius_eq_zero_of_not_squarefree sq]

theorem main : H1 → H2 → OMA.R_wp_are_there_infinitely_many_sexy_primes_R1.H2 := by
  intro upper lower
  unfold H1 at upper
  unfold H2 at lower
  unfold OMA.R_wp_are_there_infinitely_many_sexy_primes_R1.H2
  filter_upwards [upper, lower] with N hu hl
  simp_rw [switch]
  rw [sum_sub_distrib]
  linarith

end OMA.R_wp_are_there_infinitely_many_sexy_primes_R1_H2_R1
