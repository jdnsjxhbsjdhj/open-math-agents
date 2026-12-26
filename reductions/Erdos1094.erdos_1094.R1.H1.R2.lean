import OMAReductions.R_Erdos1094_erdos_1094_R1

namespace OMA.R_Erdos1094_erdos_1094_R1_H1_R2

private lemma term_dvd (n k i : ℕ) (hi : i < k) :
    n - i ∣ n.descFactorial k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Nat.descFactorial_succ]
    by_cases h : i = k
    · subst i
      exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (ih (by omega)) _

-- The unique multiple of k in the numerator is k*q. Cancel k,
-- then use that q is coprime to the binomial coefficient.
private lemma restrict_quotient (n k : ℕ) (hk : 0 < k) (hn : k ≤ n)
    (hm : n / k < (n.choose k).minFac) :
    n / k ∣ (k - 1).factorial := by
  have hd := term_dvd n k (n % k) (Nat.mod_lt n hk)
  have he : n - n % k = k * (n / k) := by
    have := Nat.mod_add_div n k
    omega
  rw [he, Nat.descFactorial_eq_factorial_mul_choose] at hd
  have hf : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ j => simpa using Nat.factorial_succ j
  rw [hf, mul_assoc] at hd
  have hc := Nat.coprime_of_lt_minFac (Nat.div_pos hn hk).ne' hm
  exact hc.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_left hk hd)

/-- The divisibility direction of Kummer's theorem. -/
def H1 : Prop :=
  ∀ n k p i : ℕ, k ≤ n → p.Prime → 0 < i →
    p ^ i ≤ k % p ^ i + (n - k) % p ^ i → p ∣ n.choose k

/-- Eventually every block indexed by a divisor q of (k-1)! with q ≥ k
has a carry in some prime base at most q at every offset r. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ k q r : ℕ, B < k → k ≤ q → q ∣ (k - 1).factorial → r < k →
    ∃ p i : ℕ, p.Prime ∧ p ≤ q ∧ 0 < i ∧
      p ^ i ≤ k % p ^ i + (k * q + r - k) % p ^ i

theorem main : H1 → H2 → OMA.R_Erdos1094_erdos_1094_R1.H1 := by
  rintro carry ⟨B, cover⟩
  refine ((Set.finite_Iic (B * B.factorial + B)).prod (Set.finite_Iic B)).subset ?_
  rintro ⟨n, k⟩ ⟨hk, htwo, hsq, hm⟩
  have hn : k ≤ n := by omega
  have hd := restrict_quotient n k hk hn (lt_of_le_of_lt (le_max_left _ _) hm)
  have he := Nat.div_add_mod n k
  have hr := Nat.mod_lt n hk
  have hb : k ≤ B := by
    by_contra! h
    obtain ⟨p, i, hp, hq, hi, hc⟩ :=
      cover k (n / k) (n % k) h ((Nat.le_div_iff_mul_le hk).2 hsq) hd hr
    rw [he] at hc
    have := Nat.minFac_le_of_dvd hp.two_le (carry n k p i hn hp hi hc)
    omega
  have hq : n / k ≤ B.factorial :=
    (Nat.le_of_dvd (Nat.factorial_pos _) hd).trans (Nat.factorial_le (by omega))
  exact ⟨show n ≤ B * B.factorial + B by
    have := Nat.mul_le_mul hb hq
    omega, hb⟩

end OMA.R_Erdos1094_erdos_1094_R1_H1_R2
