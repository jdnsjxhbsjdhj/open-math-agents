import OMAReductions.R_wp_are_there_any_wall_sun_sun_primes_R1

-- Credit: @AvPrince26
-- Reduction of wp-are-there-any-wall-sun-sun-primes.R1.H3

/- Search for a square divisor m^2 of F(n) whose root does not divide n.
There is no primality or coprimality test in this search. From any such
pair the argument extracts a prime dividing m and an index dividing n.

H1 is a local fourth-power bound, a consequence of the valuation formulas
of Lengyel. A cube in place of the fourth power fails for p = 2, n = 3.
Only this fixed threshold is required. Once p^2 divides F(n), expansion
shows that F(p*n) is p times F(n) times a factor coprime to p.

H2 is open. The reverse implication from the parent step to H2 is immediate
by choosing m equal to the prime. The condition that m does not divide n
is essential, as F(12) = 12^2 illustrates. -/

namespace OMA.R_wp_are_there_any_wall_sun_sun_primes_R1_H3_R1

def H1 : Prop :=
  ∀ p n : ℕ, p.Prime → p ^ 4 ∣ Nat.fib (p * n) → p ^ 2 ∣ Nat.fib n

def H2 : Prop :=
  ∃ m n : ℕ, m ^ 2 ∣ Nat.fib n ∧ ¬ m ∣ n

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

theorem lower_power (h₁ : H1) {p n : ℕ} (hp : p.Prime) (k : ℕ)
    (h : p ^ ((k + 1) * 2) ∣ Nat.fib (p * n)) : p ^ (k * 2) ∣ Nat.fib n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hs : p ^ 2 ∣ Nat.fib n :=
    h₁ p n hp ((pow_dvd_pow p (show 4 ≤ (k + 1) * 2 by omega)).trans h)
  cases n with
  | zero => simp
  | succ m =>
    have hpF : p ∣ Nat.fib (m + 1) :=
      (dvd_pow_self p (by decide : 2 ≠ 0)).trans hs
    have hc : Nat.Coprime p (Nat.fib m) :=
      Nat.Coprime.of_dvd_left hpF (Nat.fib_coprime_fib_succ m).symm
    obtain ⟨b, hb⟩ := hs
    obtain ⟨u, _, hu, _⟩ := fib_pair m p
    let c := Nat.fib m ^ (p - 1) + p * (b * u)
    have hunit : ¬ p ∣ c := by
      dsimp [c]
      rw [Nat.dvd_add_left (dvd_mul_right p (b * u))]
      exact hp.coprime_iff_not_dvd.mp (hc.pow_right _)
    have hf : Nat.fib (p * (m + 1)) = p * (Nat.fib (m + 1) * c) := by
      rw [Nat.mul_comm p (m + 1), hu, hb]
      dsimp [c]
      ring
    rw [show (k + 1) * 2 = k * 2 + 1 + 1 by omega, pow_succ', hf,
      Nat.mul_dvd_mul_iff_left hp.pos] at h
    exact (pow_dvd_pow p (Nat.le_succ (k * 2))).trans
      ((Nat.prime_iff.mp hp).pow_dvd_of_dvd_mul_right _ hunit h)

/-- Descending the exponent also keeps the new index a divisor of the old one. -/
theorem descend (h₁ : H1) {p : ℕ} (hp : p.Prime) (k n : ℕ)
    (h : p ^ (k * 2) ∣ Nat.fib n) (bad : ¬ p ^ k ∣ n) :
    ∃ t : ℕ, t ∣ n ∧ ¬ p ∣ t ∧ p ^ 2 ∣ Nat.fib t := by
  induction k generalizing n with
  | zero => simp at bad
  | succ k ih =>
    by_cases pn : p ∣ n
    · obtain ⟨m, rfl⟩ := pn
      have hm : ¬ p ^ k ∣ m := by
        intro he
        apply bad
        rw [pow_succ']
        exact Nat.mul_dvd_mul_left p he
      obtain ⟨t, ht, hpt, hft⟩ := ih m (lower_power h₁ hp k h) hm
      exact ⟨t, ht.trans (dvd_mul_left m p), hpt, hft⟩
    · exact ⟨n, dvd_rfl, pn,
        (pow_dvd_pow p (show 2 ≤ (k + 1) * 2 by omega)).trans h⟩

theorem extract_prime (h₁ : H1) {m n : ℕ} (hs : m ^ 2 ∣ Nat.fib n) (bad : ¬ m ∣ n) :
    ∃ p t : ℕ, p.Prime ∧ p ∣ m ∧ t ∣ n ∧ ¬ p ∣ t ∧ p ^ 2 ∣ Nat.fib t := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at bad
  push Not at bad
  obtain ⟨p, k, hp, hm, hn⟩ := bad
  have hk : k ≠ 0 := by
    rintro rfl
    simp at hn
  have hf : p ^ (k * 2) ∣ Nat.fib n := by
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hm 2).trans hs
  obtain ⟨t, ht, hpt, hft⟩ := descend h₁ hp k n hf hn
  exact ⟨p, t, hp, (dvd_pow_self p hk).trans hm, ht, hpt, hft⟩

theorem main : H1 → H2 → OMA.R_wp_are_there_any_wall_sun_sun_primes_R1.H3 := by
  rintro h₁ ⟨m, n, hs, bad⟩
  obtain ⟨p, t, hp, _, _, hpt, hft⟩ := extract_prime h₁ hs bad
  exact ⟨p, t, hp, hpt, hft⟩

end OMA.R_wp_are_there_any_wall_sun_sun_primes_R1_H3_R1
