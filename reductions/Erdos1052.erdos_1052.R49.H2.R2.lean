import OMAReductions.R_Erdos1052_erdos_1052_R49

namespace OMA.R_Erdos1052_erdos_1052_R49_H2_R2

/-- Each unitary divisor selects a subset of the distinct prime factors. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (Erdos1052.properUnitaryDivisors n).card ≤ 2 ^ n.primeFactors.card

/-- Bound the number of distinct prime factors for the small repeated primes. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    z < 1269 → n.primeFactors.card ≤ k

/-- A uniform bound in the large repeated prime range of Theorem 5.7. -/
def H3 : Prop :=
  ∃ k : ℕ, ∀ n z : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    1269 ≤ z → n.primeFactors.card ≤ k

/-- Greedy Egyptian fraction bound. In a sum of d/n equal to b/a, the
largest d has denominator q = n/d at most a times the number of terms.
Removing it replaces b/a by (b*q - a)/(a*q). Keeping 1 among the
divisors ensures that the original n is bounded at the last step. -/
lemma divisor_bound (k M : ℕ) :
    ∃ C : ℕ, ∀ (n a b : ℕ) (s : Finset ℕ), 0 < n → 0 < a → a ≤ M →
      0 < b → 1 ∈ s → s.card ≤ k → (∀ d ∈ s, d ∣ n) →
      a * s.sum id = b * n → n ≤ C := by
  induction k generalizing M with
  | zero =>
    refine ⟨0, ?_⟩
    intro n a b s hn ha ham hb hs hk
    have := Finset.card_pos.mpr ⟨1, hs⟩
    omega
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih (M * (M * (k + 1)))
    refine ⟨max C (M * (k + 1)), ?_⟩
    intro n a b s hn ha ham hb hs hk hd he
    obtain ⟨d, hds, hmax⟩ := Finset.exists_max_image s id ⟨1, hs⟩
    have hd1 : 1 ≤ d := hmax 1 hs
    obtain ⟨q, hq⟩ := hd d hds
    have hqp : 0 < q := Nat.pos_of_ne_zero (by intro h; simp [h] at hq; omega)
    have hsum : s.sum id ≤ s.card * d := by
      calc
        _ ≤ ∑ _i ∈ s, d := Finset.sum_le_sum hmax
        _ = _ := by simp
    have hbound : q ≤ M * (k + 1) := by
      apply Nat.le_of_mul_le_mul_left _ hd1
      calc
        d * q = n := hq.symm
        _ ≤ b * n := Nat.le_mul_of_pos_left n hb
        _ = a * s.sum id := he.symm
        _ ≤ M * ((k + 1) * d) :=
          Nat.mul_le_mul ham (hsum.trans (Nat.mul_le_mul_right d hk))
        _ = _ := by ac_rfl
    by_cases h : d = 1
    · subst d
      simp only [one_mul] at hq
      exact le_max_of_le_right (hq.le.trans hbound)
    have hmem : 1 ∈ s.erase d := Finset.mem_erase.mpr ⟨Ne.symm h, hs⟩
    have hpos : 0 < (s.erase d).sum id := by
      exact Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨1, hmem, Nat.one_pos⟩
    have heq : a * (s.erase d).sum id + a * d = b * n := by
      rw [← Nat.mul_add]
      exact (congrArg (a * ·) (Finset.sum_erase_add s id hds)).trans he
    have hlt : a < b * q := by
      apply Nat.lt_of_mul_lt_mul_right (a := d)
      calc
        a * d < b * n := by rw [← heq]; exact Nat.lt_add_of_pos_left (Nat.mul_pos ha hpos)
        _ = b * q * d := by rw [hq]; ac_rfl
    apply le_max_of_le_left
    apply hC n (a * q) (b * q - a) (s.erase d) hn (Nat.mul_pos ha hqp)
      (Nat.mul_le_mul ham hbound) (Nat.sub_pos_of_lt hlt) hmem
    · rw [Finset.card_erase_of_mem hds]
      omega
    · exact fun i hi => hd i (Finset.mem_of_mem_erase hi)
    · rw [Nat.sub_mul]
      apply Nat.eq_sub_of_add_eq
      calc
        _ = (a * (s.erase d).sum id + a * d) * q := by rw [hq]; ring
        _ = _ := by rw [heq]; ring

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R49.H2 := by
  rintro h1 ⟨k, hk⟩ ⟨l, hl⟩
  obtain ⟨C, hC⟩ := divisor_bound (2 ^ max k l) 1
  apply (Set.finite_Iic C).subset
  rintro n ⟨hn, z, hz⟩
  have hcard : n.primeFactors.card ≤ max k l := by
    rcases lt_or_ge z 1269 with h | h
    · exact le_max_of_le_left (hk n z hn hz h)
    · exact le_max_of_le_right (hl n z hn hz h)
  have hgt : 1 < n := by
    obtain ⟨hp, _, hd⟩ := (hz z).mpr rfl
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hn.2
      (dvd_trans (dvd_pow_self z (by decide : 2 ≠ 0)) hd))
  apply hC n 1 1 (Erdos1052.properUnitaryDivisors n) hn.2 (by decide) le_rfl (by decide)
  · simp [Erdos1052.properUnitaryDivisors, hgt]
  · exact (h1 n hn.2).trans (Nat.pow_le_pow_right (by decide) hcard)
  · exact fun d hd => (Finset.mem_filter.mp hd).2.1
  · simpa using hn.1

end OMA.R_Erdos1052_erdos_1052_R49_H2_R2
