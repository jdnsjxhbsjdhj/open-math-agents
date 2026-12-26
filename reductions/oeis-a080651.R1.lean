import OMAStatements.S_oeis_a080651

/-!
# OEIS A080651, reduction R1

Chai Wah Wu's conjecture: for `n ≥ 21`, `a(n) = A001605(n - 8)`, i.e. from its 21st term on,
A080651 (the `m > 0` with `d(m) = d(F(m))`) lists exactly the indices `m` with `F(m)` prime.

Proved here:
* `card_table`: the terms below `131` are exactly `1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23,
  26, 29, 34, 43, 47, 83, 94` (non-terms: `d(m) + 1` explicit distinct divisors of `F(m)`, checked
  in the kernel; terms: `F(m)` prime, or a product of two distinct primes, or small).
* `fib_prime_table`: the Fibonacci-prime indices below `131` are exactly `3, 4, 5, 7, 11, 13, 17,
  23, 29, 43, 47, 83` (composite indices by `fib_prime_index_prime`, the 19 prime indices with
  `F(m)` composite by an explicit factor, the primes by `norm_num`, and `F(83)` by Lucas' test).
* `prime_99194853094755497`: `F(83)` is prime (Lucas' test with witness `3`; powers computed by
  binary exponentiation, `powMod_fold`).
* `fib_prime_index_prime`, `card_divisors_eq_of_fib_prime`: every Fibonacci-prime index `m ≥ 5`
  is prime, so `d(m) = 2 = d(F(m))` and `m` is a term.
* For prime `m`, `d(m) = d(F(m))` forces `F(m)` prime (`prime_of_card_divisors_eq_two`).
* `nth_add_eq_nth_add`: two predicates that agree from `N` on satisfy
  `nth P (count P N + j) = nth Q (count Q N + j)` (finite or infinite sets alike).

Remaining steps (both about composite `m ≥ 131`):
* `H1`: `m = 2q`, `q` prime: `F(2q)` never has exactly four divisors (equivalently, `F(q)` and
  `L(q)` are not both prime); open.
* `H2`: every other composite `m ≥ 131` has `d(m) ≠ d(F(m))`. A paper argument from Carmichael's
  primitive divisor theorem gives `d(F(m)) ≥ 2^(d(m) - c) > d(m)` with `c ≤ 4` the number of
  `1, 2, 6, 12` dividing `m`; it is not formalized here.
-/

-- Credit: @PaulClark4AWC

namespace OMA.R_oeis_a080651_R1

/-- No prime `q ≥ 66` has `F(2q)` with exactly four divisors. Since `F(2q) = F(q) L(q)` with
`gcd(F(q), L(q)) = 1` for odd `q`, this says that `F(q)` and the Lucas number `L(q)` are never
both prime for a prime `q ≥ 66`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 66 ≤ q → (Nat.divisors (Nat.fib (2 * q))).card ≠ 4

/-- A composite `m ≥ 131` that is not twice a prime never has `d(m) = d(F(m))`. -/
def H2 : Prop :=
  ∀ m : ℕ, 131 ≤ m → ¬ m.Prime → (∀ q : ℕ, q.Prime → m ≠ 2 * q) →
    (Nat.divisors m).card ≠ (Nat.divisors (Nat.fib m)).card

/-- If `m ≥ 5` and `F(m)` is prime, then `m` is prime. -/
theorem fib_prime_index_prime {m : ℕ} (hm : 5 ≤ m) (h : (Nat.fib m).Prime) : m.Prime := by
  by_contra hc
  have hm0 : 0 < m := by omega
  have hp2 : 2 ≤ m.minFac := (Nat.minFac_prime (by omega)).two_le
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hc
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  set p := m.minFac with hp
  obtain ⟨q, hq⟩ := hdvd
  have hqm : q ∣ m := ⟨p, by rw [hq]; ring⟩
  have hpq : p ≤ q := by
    by_contra hlt
    have hlt : q < p := Nat.lt_of_not_le hlt
    have : p * q < p * p := Nat.mul_lt_mul_of_pos_left hlt (by omega)
    nlinarith
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hlt : q < 3 := Nat.lt_of_not_le hlt
    have : p * q ≤ 2 * 2 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hqlt : q < m := by nlinarith
  have hfd : Nat.fib q ∣ Nat.fib m := Nat.fib_dvd q m hqm
  have hf2 : 2 ≤ Nat.fib q := by
    have : Nat.fib 3 ≤ Nat.fib q := Nat.fib_mono hq3
    simpa [Nat.fib] using this
  have hflt : Nat.fib q < Nat.fib m := by
    have := Nat.fib_add_two_strictMono (show q - 2 < m - 2 by omega)
    simp only at this
    rwa [show q - 2 + 2 = q by omega, show m - 2 + 2 = m by omega] at this
  rcases h.eq_one_or_self_of_dvd _ hfd with h1 | h1 <;> omega

/-- Every Fibonacci-prime index `m ≥ 5` satisfies `d(m) = d(F(m))` (both are `2`). -/
theorem card_divisors_eq_of_fib_prime {m : ℕ} (hm : 5 ≤ m) (h : (Nat.fib m).Prime) :
    (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card := by
  have hmp := fib_prime_index_prime hm h
  rw [hmp.divisors, h.divisors, Finset.card_pair hmp.one_lt.ne, Finset.card_pair h.one_lt.ne]

/-- A number with a divisor strictly between `1` and itself is not prime. -/
theorem not_prime_of_dvd {n d : ℕ} (h1 : d ∣ n) (h2 : 1 < d) (h3 : d < n) : ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd d h1 with h | h <;> omega

/-- `F(3) = 2` is prime. -/
theorem fib_3_prime : (Nat.fib 3).Prime := by
  rw [show Nat.fib 3 = 2 by decide +kernel]
  norm_num

/-- `F(4) = 3` is prime. -/
theorem fib_4_prime : (Nat.fib 4).Prime := by
  rw [show Nat.fib 4 = 3 by decide +kernel]
  norm_num

/-- `F(5) = 5` is prime. -/
theorem fib_5_prime : (Nat.fib 5).Prime := by
  rw [show Nat.fib 5 = 5 by decide +kernel]
  norm_num

/-- `F(7) = 13` is prime. -/
theorem fib_7_prime : (Nat.fib 7).Prime := by
  rw [show Nat.fib 7 = 13 by decide +kernel]
  norm_num

/-- `F(11) = 89` is prime. -/
theorem fib_11_prime : (Nat.fib 11).Prime := by
  rw [show Nat.fib 11 = 89 by decide +kernel]
  norm_num

/-- `F(13) = 233` is prime. -/
theorem fib_13_prime : (Nat.fib 13).Prime := by
  rw [show Nat.fib 13 = 233 by decide +kernel]
  norm_num

/-- `F(17) = 1597` is prime. -/
theorem fib_17_prime : (Nat.fib 17).Prime := by
  rw [show Nat.fib 17 = 1597 by decide +kernel]
  norm_num

/-- `F(23) = 28657` is prime. -/
theorem fib_23_prime : (Nat.fib 23).Prime := by
  rw [show Nat.fib 23 = 28657 by decide +kernel]
  norm_num

/-- `F(29) = 514229` is prime. -/
theorem fib_29_prime : (Nat.fib 29).Prime := by
  rw [show Nat.fib 29 = 514229 by decide +kernel]
  norm_num

set_option maxRecDepth 100000 in
/-- `F(43) = 433494437` is prime. -/
theorem fib_43_prime : (Nat.fib 43).Prime := by
  rw [show Nat.fib 43 = 433494437 by decide +kernel]
  norm_num

set_option maxRecDepth 100000 in
/-- `F(47) = 2971215073` is prime. -/
theorem fib_47_prime : (Nat.fib 47).Prime := by
  rw [show Nat.fib 47 = 2971215073 by decide +kernel]
  norm_num

/-- The Fibonacci-prime table for `0 ≤ m < 17`. -/
theorem fib_prime_table_0 : ∀ m : ℕ, 0 ≤ m → m < 17 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (by rw [Nat.fib_zero]; exact Nat.not_prime_zero) (by simp)
  · exact iff_of_false (by rw [Nat.fib_one]; exact Nat.not_prime_one) (by simp)
  · exact iff_of_false (by rw [Nat.fib_two]; exact Nat.not_prime_one) (by simp)
  · exact iff_of_true fib_3_prime (by simp)
  · exact iff_of_true fib_4_prime (by simp)
  · exact iff_of_true fib_5_prime (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_true fib_7_prime (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_true fib_11_prime (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_true fib_13_prime (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime table for `17 ≤ m < 33`. -/
theorem fib_prime_table_1 : ∀ m : ℕ, 17 ≤ m → m < 33 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_true fib_17_prime (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 37) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_true fib_23_prime (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_true fib_29_prime (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 557) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime table for `33 ≤ m < 40`. -/
theorem fib_prime_table_2 : ∀ m : ℕ, 33 ≤ m → m < 40 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 73) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime table for `40 ≤ m < 46`. -/
theorem fib_prime_table_3 : ∀ m : ℕ, 40 ≤ m → m < 46 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 2789) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_true fib_43_prime (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime table for `46 ≤ m < 50`. -/
theorem fib_prime_table_4 : ∀ m : ℕ, 46 ≤ m → m < 50 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_true fib_47_prime (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime table for `50 ≤ m < 66`. -/
theorem fib_prime_table_5 : ∀ m : ℕ, 50 ≤ m → m < 66 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 953) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 353) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 4513) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime table for `66 ≤ m < 82`. -/
theorem fib_prime_table_6 : ∀ m : ℕ, 66 ≤ m → m < 82 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 269) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 6673) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 9375829) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 157) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime table for `82 ≤ m < 99`. -/
theorem fib_prime_table_7 (h83 : (Nat.fib 83).Prime) : ∀ m : ℕ, 82 ≤ m → m < 99 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_true h83 (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 1069) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 193) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime table for `99 ≤ m < 115`. -/
theorem fib_prime_table_8 : ∀ m : ℕ, 99 ≤ m → m < 115 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 743519377) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 519121) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 1247833) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 827728777) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 677) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime table for `115 ≤ m < 131`. -/
theorem fib_prime_table_9 : ∀ m : ℕ, 115 ≤ m → m < 131 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (not_prime_of_dvd (d := 27941) (by decide +kernel) (by norm_num) (by decide +kernel)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)
  · exact iff_of_false (fun hp => absurd (fib_prime_index_prime (by norm_num) hp) (by norm_num)) (by simp)

/-- The Fibonacci-prime indices below `131`, given that `F(83)` is prime: composite indices
`m ≥ 5` by `fib_prime_index_prime`, the 19 prime indices with `F(m)` composite by an explicit
factor, the other `F(m)` prime by `norm_num`. -/
theorem fib_prime_table (h83 : (Nat.fib 83).Prime) : ∀ m : ℕ, m < 131 →
    ((Nat.fib m).Prime ↔ m ∈ ({3, 4, 5, 7, 11, 13, 17, 23, 29, 43, 47, 83} : Finset ℕ)) := by
  intro m hm
  rcases Nat.lt_or_ge m 17 with h0 | h0
  · exact fib_prime_table_0 m (Nat.zero_le m) h0
  rcases Nat.lt_or_ge m 33 with h1 | h1
  · exact fib_prime_table_1 m h0 h1
  rcases Nat.lt_or_ge m 40 with h2 | h2
  · exact fib_prime_table_2 m h1 h2
  rcases Nat.lt_or_ge m 46 with h3 | h3
  · exact fib_prime_table_3 m h2 h3
  rcases Nat.lt_or_ge m 50 with h4 | h4
  · exact fib_prime_table_4 m h3 h4
  rcases Nat.lt_or_ge m 66 with h5 | h5
  · exact fib_prime_table_5 m h4 h5
  rcases Nat.lt_or_ge m 82 with h6 | h6
  · exact fib_prime_table_6 m h5 h6
  rcases Nat.lt_or_ge m 99 with h7 | h7
  · exact fib_prime_table_7 h83 m h6 h7
  rcases Nat.lt_or_ge m 115 with h8 | h8
  · exact fib_prime_table_8 m h7 h8
  · exact fib_prime_table_9 m h8 hm

/-- A list of distinct divisors of `n ≠ 0` is no longer than the list of all divisors. -/
theorem card_divisors_ge_of_list {n : ℕ} (hn : n ≠ 0) (l : List ℕ)
    (hl : l.Nodup ∧ ∀ x ∈ l, x ∣ n) : l.length ≤ (Nat.divisors n).card := by
  rw [← List.toFinset_card_of_nodup hl.1]
  apply Finset.card_le_card
  intro x hx
  rw [List.mem_toFinset] at hx
  exact Nat.mem_divisors.2 ⟨hl.2 x hx, hn⟩

/-- If `n ≠ 0` has more than `k = d(m)` distinct divisors, then `d(m) ≠ d(n)`. -/
theorem ne_of_list {m n k : ℕ} (hn : n ≠ 0) (l : List ℕ) (hl : l.Nodup ∧ ∀ x ∈ l, x ∣ n)
    (hlen : k < l.length) (hm : (Nat.divisors m).card = k) :
    (Nat.divisors m).card ≠ (Nat.divisors n).card := by
  have := card_divisors_ge_of_list hn l hl
  omega

/-- A product of two distinct primes has four divisors. -/
theorem card_divisors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (Nat.divisors (p * q)).card = 4 := by
  rw [Nat.Coprime.card_divisors_mul ((Nat.coprime_primes hp hq).2 hpq), hp.divisors, hq.divisors,
    Finset.card_pair hp.one_lt.ne, Finset.card_pair hq.one_lt.ne]

set_option maxRecDepth 100000 in
/-- `F(94) = 2971215073 * 6643838879`, a product of two distinct primes. -/
theorem fib_94_card : (Nat.divisors (Nat.fib 94)).card = 4 := by
  rw [show Nat.fib 94 = 2971215073 * 6643838879 by decide +kernel]
  exact card_divisors_mul_primes (by norm_num) (by norm_num) (by norm_num)

/-- The divisor-count table for `0 ≤ m < 10`. -/
theorem card_table_0 : ∀ m : ℕ, 0 ≤ m → m < 10 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (by decide +kernel) (by simp)
  · exact iff_of_true (by decide +kernel) (by simp)
  · exact iff_of_false (by decide +kernel) (by simp)
  · exact iff_of_true (by decide +kernel) (by simp)
  · exact iff_of_false (by decide +kernel) (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) fib_5_prime⟩ (by simp)
  · exact iff_of_true (by decide +kernel) (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) fib_7_prime⟩ (by simp)
  · exact iff_of_true ⟨by norm_num, by rw [show Nat.fib 8 = 3 * 7 by decide +kernel, card_divisors_mul_primes (by norm_num) (by norm_num) (by norm_num)]; decide +kernel⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 3) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 17, 34] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `10 ≤ m < 20`. -/
theorem card_table_1 : ∀ m : ℕ, 10 ≤ m → m < 20 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_true ⟨by norm_num, by rw [show Nat.fib 10 = 5 * 11 by decide +kernel, card_divisors_mul_primes (by norm_num) (by norm_num) (by norm_num)]; decide +kernel⟩ (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) fib_11_prime⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 6, 8, 9] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) fib_13_prime⟩ (by simp)
  · exact iff_of_true ⟨by norm_num, by rw [show Nat.fib 14 = 13 * 29 by decide +kernel, card_divisors_mul_primes (by norm_num) (by norm_num) (by norm_num)]; decide +kernel⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 5, 10, 61] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 5) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 7, 21, 47, 141] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) fib_17_prime⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 8, 17, 19, 34] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 37, 113] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `20 ≤ m < 30`. -/
theorem card_table_2 : ∀ m : ℕ, 20 ≤ m → m < 30 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 5, 11, 15, 33, 41] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 13, 26, 421] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, by rw [show Nat.fib 22 = 89 * 199 by decide +kernel, card_divisors_mul_primes (by norm_num) (by norm_num) (by norm_num)]; decide +kernel⟩ (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) fib_23_prime⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 6, 7, 8, 9, 12] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 3) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 25, 3001] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, by rw [show Nat.fib 26 = 233 * 521 by decide +kernel, card_divisors_mul_primes (by norm_num) (by norm_num) (by norm_num)]; decide +kernel⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 17, 34, 53] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 13, 29, 39, 87, 281] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) fib_29_prime⟩ (by simp)

/-- The divisor-count table for `30 ≤ m < 40`. -/
theorem card_table_3 : ∀ m : ℕ, 30 ≤ m → m < 40 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 5, 8, 10, 11, 20, 22] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 557, 2417] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 7, 21, 47, 141, 329] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 89, 178, 19801] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, by rw [show Nat.fib 34 = 1597 * 3571 by decide +kernel, card_divisors_mul_primes (by norm_num) (by norm_num) (by norm_num)]; decide +kernel⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 13, 65, 141961] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 9) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 6, 8, 9, 12, 16, 17] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 73, 149] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 37, 113, 4181, 9349] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 233, 466, 135721] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `40 ≤ m < 50`. -/
theorem card_table_4 : ∀ m : ℕ, 40 ≤ m → m < 50 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 5, 7, 11, 15, 21, 33, 35] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2789, 59369] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 8, 13, 26, 29, 52, 58] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) fib_43_prime⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 43, 89, 129, 199, 267] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 5, 10, 17, 34, 61] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 139, 461, 28657, 64079] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) fib_47_prime⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 10) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 3) (Nat.fib_pos.2 (by norm_num)).ne' [1, 13, 97, 1261] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `50 ≤ m < 60`. -/
theorem card_table_5 : ∀ m : ℕ, 50 ≤ m → m < 60 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 11, 25, 55, 101, 151] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 1597, 3194, 6376021] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 233, 521, 699, 1563, 90481] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 953, 55945741] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 8, 17, 19, 34, 38, 53] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 89, 445, 661] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 7, 13, 21, 29, 39, 49, 87] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 37, 74, 113] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 59, 19489, 514229, 1149851] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 353, 2710260697] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `60 ≤ m < 70`. -/
theorem card_table_6 : ∀ m : ℕ, 60 ≤ m → m < 70 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 12) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 15, 16] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 4513, 555003497] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 557, 2417, 1346269, 3010349] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 13, 17, 26, 34, 221] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 7) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 7, 21, 47, 141, 329, 987] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 233, 1165, 14736206161] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 8, 89, 178, 199, 356, 398] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 269, 116849] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 67, 201, 1597, 3571, 4791] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 137, 274, 829] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `70 ≤ m < 80`. -/
theorem card_table_7 : ∀ m : ℕ, 70 ≤ m → m < 80 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 11, 13, 29, 55, 65, 71, 143] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 6673, 46165371073] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 12) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 17, 18] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 9375829, 86020717] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 73, 149, 2221, 10877] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 5, 10, 25, 50, 61] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 37, 111, 113, 339, 4181] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 13, 89, 1157, 988681] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 8, 79, 158, 233, 316, 466] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 157, 92180471494753] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `80 ≤ m < 90`. -/
theorem card_table_8 (h83 : (Nat.fib 83).Prime) : ∀ m : ℕ, 80 ≤ m → m < 90 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 10) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 5, 7, 11, 15, 21, 33, 35, 41, 47] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 5) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 17, 34, 53, 106] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2789, 59369, 165580141, 370248451] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, card_divisors_eq_of_fib_prime (by norm_num) h83⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 12) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 6, 8, 9, 12, 13, 16, 18, 24, 26] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 1597, 7985, 9521] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 6709, 144481, 433494437, 969323029] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 173, 346, 514229] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 7, 21, 43, 89, 129, 199, 263] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 1069, 1665088321800481] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `90 ≤ m < 100`. -/
theorem card_table_9 : ∀ m : ℕ, 90 ≤ m → m < 100 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 12) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 5, 8, 10, 11, 17, 19, 20, 22, 31, 34] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 13, 169, 233, 3029] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 139, 417, 461, 1383, 4969] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 557, 1114, 2417] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_true ⟨by norm_num, by rw [fib_94_card]; decide +kernel⟩ (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 37, 113, 185] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 12) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 6, 7, 8, 9, 12, 14, 16, 18, 21] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 193, 389] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 13, 29, 97, 377, 1261, 2813] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 17, 34, 89, 178, 197] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `100 ≤ m < 110`. -/
theorem card_table_10 : ∀ m : ℕ, 100 ≤ m → m < 110 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 9) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 5, 11, 15, 25, 33, 41, 55, 75] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 743519377, 770857978613] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 8, 919, 1597, 1838, 3194, 3469] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 519121, 5644193] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 7, 21, 103, 233, 309, 521, 699] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 5, 10, 13, 26, 61, 65, 122] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 953, 55945741, 53316291173, 119218851371] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 1247833, 8242065050061761] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 12) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 6, 8, 9, 12, 16, 17, 18, 19, 24] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 827728777, 32529675488417] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `110 ≤ m < 120`. -/
theorem card_table_11 : ∀ m : ℕ, 110 ≤ m → m < 120 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 11, 55, 89, 121, 199, 331, 445] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 73, 146, 149] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 10) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 7, 13, 21, 29, 39, 47, 49, 87, 91] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 677, 272602401466814027129] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 8, 37, 74, 113, 148, 226] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 1381, 6905, 28657] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 59, 177, 347, 1041, 19489] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 17, 34, 233, 466, 3961] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 353, 709, 8969, 250277] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 13, 1597, 20761, 159512939815855788121] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `120 ≤ m < 130`. -/
theorem card_table_12 : ∀ m : ℕ, 120 ≤ m → m < 130 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 16) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 3) (Nat.fib_pos.2 (by norm_num)).ne' [1, 89, 97415813466381445596089, 8670007398507948658051921] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 4513, 555003497, 2504730781961, 5600748293801] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 2789, 5578, 59369] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 6) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 557, 1671, 2417, 7251, 1346269] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 25, 125, 3001] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 12) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 4, 8, 13, 17, 19, 26, 29, 34, 38, 52, 58] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 2) (Nat.fib_pos.2 (by norm_num)).ne' [1, 27941, 5568053048227732210073] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 3, 7, 21, 47, 127, 141, 329, 381] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)
  · exact iff_of_false (fun h => ne_of_list (k := 4) (Nat.fib_pos.2 (by norm_num)).ne' [1, 2, 257, 514, 5417] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The divisor-count table for `130 ≤ m < 131`. -/
theorem card_table_13 : ∀ m : ℕ, 130 ≤ m → m < 131 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hlo hhi
  interval_cases m
  · exact iff_of_false (fun h => ne_of_list (k := 8) (Nat.fib_pos.2 (by norm_num)).ne' [1, 5, 11, 55, 131, 233, 521, 655, 1165] (by decide +kernel) (by decide) (by decide +kernel) h.2) (by simp)

/-- The terms of A080651 below `131`, given that `F(83)` is prime. -/
theorem card_table (h83 : (Nat.fib 83).Prime) : ∀ m : ℕ, m < 131 →
    ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔ m ∈ ({1, 3, 5, 6, 7, 8, 10, 11, 13, 14, 17, 22, 23, 26, 29, 34, 43, 47, 83, 94} : Finset ℕ)) := by
  intro m hm
  rcases Nat.lt_or_ge m 10 with h0 | h0
  · exact card_table_0 m (Nat.zero_le m) h0
  rcases Nat.lt_or_ge m 20 with h1 | h1
  · exact card_table_1 m h0 h1
  rcases Nat.lt_or_ge m 30 with h2 | h2
  · exact card_table_2 m h1 h2
  rcases Nat.lt_or_ge m 40 with h3 | h3
  · exact card_table_3 m h2 h3
  rcases Nat.lt_or_ge m 50 with h4 | h4
  · exact card_table_4 m h3 h4
  rcases Nat.lt_or_ge m 60 with h5 | h5
  · exact card_table_5 m h4 h5
  rcases Nat.lt_or_ge m 70 with h6 | h6
  · exact card_table_6 m h5 h6
  rcases Nat.lt_or_ge m 80 with h7 | h7
  · exact card_table_7 m h6 h7
  rcases Nat.lt_or_ge m 90 with h8 | h8
  · exact card_table_8 h83 m h7 h8
  rcases Nat.lt_or_ge m 100 with h9 | h9
  · exact card_table_9 m h8 h9
  rcases Nat.lt_or_ge m 110 with h10 | h10
  · exact card_table_10 m h9 h10
  rcases Nat.lt_or_ge m 120 with h11 | h11
  · exact card_table_11 m h10 h11
  rcases Nat.lt_or_ge m 130 with h12 | h12
  · exact card_table_12 m h11 h12
  · exact card_table_13 m h12 hm

/-- Binary modular exponentiation, read most significant bit first. -/
theorem powMod_fold (a p : ℕ) (bits : List Bool) : ∀ acc n : ℕ, acc = a ^ n % p →
    bits.foldl (fun acc b => if b then acc * acc * a % p else acc * acc % p) acc
      = a ^ (bits.foldl (fun n b => 2 * n + if b then 1 else 0) n) % p := by
  induction bits with
  | nil => intro acc n h; simpa using h
  | cons b bs ih =>
    intro acc n h
    simp only [List.foldl_cons]
    apply ih
    subst h
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have h1 : a ^ n % p * (a ^ n % p) ≡ a ^ n * a ^ n [MOD p] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      rw [two_mul, pow_add]
      exact h1
    · simp only [↓reduceIte]
      have h1 : a ^ n % p * (a ^ n % p) * a ≡ a ^ n * a ^ n * a [MOD p] :=
        ((Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)).mul_right a
      rw [two_mul, pow_succ, pow_add]
      exact h1

/-- `(a : ZMod p) ^ e = 1` checked by binary modular exponentiation. -/
theorem zmod_pow_eq_one_iff (a p e : ℕ) (bits : List Bool)
    (he : bits.foldl (fun n b => 2 * n + if b then 1 else 0) 0 = e) :
    ((a : ZMod p) ^ e = 1 ↔
      bits.foldl (fun acc b => if b then acc * acc * a % p else acc * acc % p) (1 % p) = 1 % p) := by
  rw [powMod_fold a p bits (1 % p) 0 (by simp), he, ← Nat.cast_pow, ← Nat.cast_one,
    ZMod.natCast_eq_natCast_iff']
set_option maxRecDepth 100000 in
/-- `99194853094755497 = F(83)` is prime: Lucas' test with witness `3`, where
`p - 1 = 2^3 * 13 * 29 * 211 * 421 * 370248451`. -/
theorem prime_99194853094755497 : Nat.Prime 99194853094755497 := by
  refine lucas_primality 99194853094755497 (3 : ℕ) ?_ ?_
  · rw [zmod_pow_eq_one_iff 3 _ _ [true, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, true, false, false, false, true, false, true, true, true, true, true, true, false, false, true, false, false, false, false, true, false, true, false, false, false, true, true, false, false, true, false, true, false, true, false, false, false] (by decide +kernel)]
    decide +kernel
  · intro q hq hdvd
    have hfac : 99194853094755497 - 1 = 2 ^ 3 * 13 * 29 * 211 * 421 * 370248451 := by norm_num
    rw [hfac] at hdvd
    have h13 : Nat.Prime 13 := by norm_num
    have h29 : Nat.Prime 29 := by norm_num
    have h211 : Nat.Prime 211 := by norm_num
    have h421 : Nat.Prime 421 := by norm_num
    have hbig : Nat.Prime 370248451 := by norm_num
    have hq' : q = 2 ∨ q = 13 ∨ q = 29 ∨ q = 211 ∨ q = 421 ∨ q = 370248451 := by
      rcases (Nat.Prime.dvd_mul hq).1 hdvd with h | h
      · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
        · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
          · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
            · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
              · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
              · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h13).1 h))
            · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h29).1 h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h211).1 h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h421).1 h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq hbig).1 h)))))
    rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Ne, zmod_pow_eq_one_iff 3 _ _ [true, false, true, true, false, false, false, false, false, false, true, true, false, true, false, false, true, false, false, true, true, false, false, false, true, false, true, true, true, true, true, true, false, false, true, false, false, false, false, true, false, true, false, false, false, true, true, false, false, true, false, true, false, true, false, false] (by decide +kernel)]
      decide +kernel
    · rw [Ne, zmod_pow_eq_one_iff 3 _ _ [true, true, false, true, true, false, false, false, true, true, false, true, true, true, true, false, false, true, false, false, false, true, false, true, true, true, false, true, false, true, true, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, false, true, false, false, false] (by decide +kernel)]
      decide +kernel
    · rw [Ne, zmod_pow_eq_one_iff 3 _ _ [true, true, false, false, false, false, true, false, false, true, true, false, true, true, true, true, false, false, false, false, false, false, false, false, true, true, false, true, false, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, true, false, false, true, false, false, false] (by decide +kernel)]
      decide +kernel
    · rw [Ne, zmod_pow_eq_one_iff 3 _ _ [true, true, false, true, false, true, false, true, true, true, false, false, true, false, false, false, true, true, true, false, true, false, false, true, true, true, false, true, true, false, true, false, true, false, false, false, true, false, true, true, true, true, false, true, true, true, false, false, false] (by decide +kernel)]
      decide +kernel
    · rw [Ne, zmod_pow_eq_one_iff 3 _ _ [true, true, false, true, false, true, true, false, false, true, false, false, true, false, true, false, true, true, true, false, true, false, false, true, false, false, true, true, false, false, false, true, false, true, true, false, true, false, false, true, true, false, false, false, true, false, false, false] (by decide +kernel)]
      decide +kernel
    · rw [Ne, zmod_pow_eq_one_iff 3 _ _ [true, true, true, true, true, true, true, true, true, false, false, false, false, false, false, false, true, true, false, false, false, false, true, true, true, false, false, false] (by decide +kernel)]
      decide +kernel

/-- `F(83) = 99194853094755497` is prime. -/
theorem fib_83_prime : (Nat.fib 83).Prime := by
  rw [show Nat.fib 83 = 99194853094755497 by decide +kernel]
  exact prime_99194853094755497

/-- A number with exactly two divisors is prime. -/
theorem prime_of_card_divisors_eq_two {n : ℕ} (h : (Nat.divisors n).card = 2) : n.Prime := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at h
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp at h
  rw [Nat.prime_def]
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.1 h
  have h1 : 1 ∈ Nat.divisors n := Nat.mem_divisors.2 ⟨one_dvd n, hn0⟩
  have hn : n ∈ Nat.divisors n := Nat.mem_divisors.2 ⟨dvd_refl n, hn0⟩
  rw [hs] at h1 hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 hn
  refine ⟨by omega, fun m hm => ?_⟩
  have hm' : m ∈ Nat.divisors n := Nat.mem_divisors.2 ⟨hm, hn0⟩
  rw [hs] at hm'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm'
  rcases hm' with h' | h' <;> rcases h1 with h1 | h1 <;> rcases hn with hn | hn <;>
    first
    | exact Or.inl (by omega)
    | exact Or.inr (by omega)

/-- Counting relation from `N` on, for two predicates that agree from `N` on. -/
theorem count_add_eq {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {N : ℕ}
    (hPQ : ∀ m, N ≤ m → (P m ↔ Q m)) :
    ∀ m, N ≤ m → Nat.count P m + Nat.count Q N = Nat.count Q m + Nat.count P N := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases hp : P k
    · have hq : Q k := (hPQ k hk).1 hp
      simp only [hp, hq, ↓reduceIte]
      omega
    · have hq : ¬ Q k := fun hq => hp ((hPQ k hk).2 hq)
      simp only [hp, hq, ↓reduceIte]
      omega

/-- One side of `nth_add_eq_nth_add`. -/
theorem nth_add_eq_nth_add_aux {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {N : ℕ}
    (hPQ : ∀ m, N ≤ m → (P m ↔ Q m)) (j : ℕ)
    (hne : Nat.nth P (Nat.count P N + j) ≠ 0) :
    Nat.nth Q (Nat.count Q N + j) = Nat.nth P (Nat.count P N + j) := by
  have hx : P (Nat.nth P (Nat.count P N + j)) := Nat.nth_mem_of_ne_zero hne
  have hcx : Nat.count P (Nat.nth P (Nat.count P N + j)) = Nat.count P N + j :=
    Nat.count_nth (fun hf => Nat.lt_card_toFinset_of_nth_ne_zero hne hf)
  have hNx : N ≤ Nat.nth P (Nat.count P N + j) := by
    by_contra hlt
    have hlt : Nat.nth P (Nat.count P N + j) < N := Nat.lt_of_not_le hlt
    have h1 : Nat.count P (Nat.nth P (Nat.count P N + j) + 1) ≤ Nat.count P N :=
      Nat.count_monotone P hlt
    rw [Nat.count_succ] at h1
    simp only [hx, ↓reduceIte] at h1
    omega
  have hQx : Q (Nat.nth P (Nat.count P N + j)) := (hPQ _ hNx).1 hx
  have hrel := count_add_eq hPQ _ hNx
  have hcq : Nat.count Q (Nat.nth P (Nat.count P N + j)) = Nat.count Q N + j := by omega
  rw [← hcq, Nat.nth_count hQx]

/-- Two predicates that agree from `N` on have the same elements past their counts below `N`. -/
theorem nth_add_eq_nth_add {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q] {N : ℕ}
    (hPQ : ∀ m, N ≤ m → (P m ↔ Q m)) (j : ℕ) :
    Nat.nth P (Nat.count P N + j) = Nat.nth Q (Nat.count Q N + j) := by
  by_cases hP : Nat.nth P (Nat.count P N + j) = 0
  · by_cases hQ : Nat.nth Q (Nat.count Q N + j) = 0
    · rw [hP, hQ]
    · exact nth_add_eq_nth_add_aux (fun m hm => (hPQ m hm).symm) j hQ
  · exact (nth_add_eq_nth_add_aux hPQ j hP).symm

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080651.main := by
  intro h1 h2 n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = 21 + j := ⟨n - 21, by omega⟩
  have hPQ : ∀ m, 131 ≤ m →
      ((0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) ↔
        (Nat.fib m).Prime) := by
    intro m hm
    constructor
    · rintro ⟨-, hd⟩
      by_cases hmp : m.Prime
      · rw [hmp.divisors, Finset.card_pair hmp.one_lt.ne] at hd
        exact prime_of_card_divisors_eq_two hd.symm
      · by_cases h2q : ∃ q : ℕ, q.Prime ∧ m = 2 * q
        · obtain ⟨q, hq, rfl⟩ := h2q
          have hq2 : (2 : ℕ) ≠ q := by omega
          rw [card_divisors_mul_primes Nat.prime_two hq hq2] at hd
          exact absurd hd.symm (h1 q hq (by omega))
        · exact absurd hd (h2 m hm hmp (fun q hq hm' => h2q ⟨q, hq, hm'⟩))
    · intro hp
      exact ⟨by omega, card_divisors_eq_of_fib_prime (by omega) hp⟩
  have hcA : Nat.count
      (fun m => 0 < m ∧ (Nat.divisors m).card = (Nat.divisors (Nat.fib m)).card) 131 = 20 := by
    rw [Nat.count_eq_card_filter_range,
      Finset.filter_congr (fun m hm => card_table fib_83_prime m (Finset.mem_range.1 hm))]
    decide
  have hcB : Nat.count (fun m => (Nat.fib m).Prime) 131 = 12 := by
    rw [Nat.count_eq_card_filter_range,
      Finset.filter_congr (fun m hm => fib_prime_table fib_83_prime m (Finset.mem_range.1 hm))]
    decide
  have key := nth_add_eq_nth_add hPQ j
  rw [hcA, hcB] at key
  have e1 : 21 + j - 1 = 20 + j := by omega
  have e2 : 21 + j - 8 - 1 = 12 + j := by omega
  simp only [OMA.S_oeis_a080651.a, OMA.S_oeis_a080651.b, e1, e2]
  exact key

end OMA.R_oeis_a080651_R1
