import OMAReductions.R_wp_are_there_any_wall_sun_sun_primes_R1

-- Credit: @AvPrince26
-- Step wp-are-there-any-wall-sun-sun-primes.R1.H2

/- Given a divisor d of F(n) and a positive n, we can characterize the
multipliers k for which F(n) * d divides F(k*n). After cancelling F(n),
the only relevant term is k times a unit modulo d, since consecutive
Fibonacci numbers are coprime. Take k = d for the requested implication. -/

namespace FibonacciMultiplier

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ee65b3d771b09f24e4f0aaa7be71b6d4446684f9/proofs/oeis-a250093.lean#L283-L304 (via LTS Wiki)
lemma fib_pair (d t : ℕ) :
    ∃ u v : ℕ,
      Nat.fib ((d + 1) * t) =
          Nat.fib (d + 1) * (t * Nat.fib d ^ (t - 1) + Nat.fib (d + 1) * u) ∧
      Nat.fib ((d + 1) * t + 1) = Nat.fib d ^ t + Nat.fib (d + 1) * v := by
  induction t with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    let m := (d + 1) * t
    change Nat.fib m = _ at hu
    change Nat.fib (m + 1) = _ at hv
    have hf : t * Nat.fib d ^ (t - 1) * Nat.fib d = t * Nat.fib d ^ t := by
      cases t <;> simp [pow_succ, mul_assoc]
    have h₁ : (d + 1) * (t + 1) = m + d + 1 := by dsimp [m]; ring
    have h₂ : (d + 1) * (t + 1) + 1 = (m + 1) + d + 1 := by dsimp [m]; ring
    refine ⟨u * Nat.fib d + v, v * Nat.fib d + Nat.fib (m + 1 + 1), ?_, ?_⟩
    · rw [h₁, Nat.fib_add, hu, hv]
      simp only [Nat.add_sub_cancel]
      linear_combination (Nat.fib (d+1)) * hf
    · rw [h₂, Nat.fib_add, hv, pow_succ]
      ring

theorem dvd_fib_mul_iff {n d : ℕ} (hn : 0 < n) (hd : d ∣ Nat.fib n) (k : ℕ) :
    Nat.fib n * d ∣ Nat.fib (k * n) ↔ d ∣ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨u, _, hu, _⟩ := fib_pair m k
  have hc : Nat.Coprime d (Nat.fib m) :=
    Nat.Coprime.of_dvd_left hd (Nat.fib_coprime_fib_succ m).symm
  rw [Nat.mul_comm k, hu, Nat.mul_dvd_mul_iff_left (Nat.fib_pos.mpr hn),
      Nat.dvd_add_left (dvd_mul_of_dvd_left hd u)]
  exact (hc.pow_right (k - 1)).dvd_mul_right

end FibonacciMultiplier

theorem OMA.solution : OMA.R_wp_are_there_any_wall_sun_sun_primes_R1.H2 := by
  intro p n h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [sq]
  exact dvd_trans (Nat.mul_dvd_mul h dvd_rfl)
    ((FibonacciMultiplier.dvd_fib_mul_iff hn h p).mpr dvd_rfl)
