import OMAReductions.R_Erdos686_erdos_686_variants_four_R3

namespace OMA.R_Erdos686_erdos_686_variants_four_R3_H2_R1

/-- One-step error bound at the last crossing. This follows by excluding
the endpoint k*d and clearing the two adjacent factorial ratios. -/
def H1 : Prop :=
  ∀ k d : ℕ, 5 ≤ k → k ≤ d →
    let b := fun t : ℕ => (t+1).ascFactorial k
    let n := Nat.findGreatest (fun t => 4*b t ≤ b (t+d)) (k*d)
    let w := (n+1)*(n+d+1+k)
    4*b n ≤ b (n+d) ∧ b (n+d)*w < 4*b n*(w+k*d)

/-- Find a crossing where the deficits in base-p carries can all be
covered by the prime factors of a single small positive integer q.
Only primes up to the end of the first block need testing. -/
def H2 : Prop :=
  ∃ k d q : ℕ, 5 ≤ k ∧ k ≤ d ∧ k ≠ 6 ∧ k ≠ 8 ∧ k ≠ 12 ∧ 0 < q ∧
    let b := fun t : ℕ => (t+1).ascFactorial k
    let n := Nat.findGreatest (fun t => 4*b t ≤ b (t+d)) (k*d)
    let carries := fun p t k : ℕ =>
      ((Finset.Ico 1 (Nat.log p (t+k)+1)).filter
        (fun i => p^i ≤ k % p^i + t % p^i)).card
    4*q*(k*d) ≤ (n+1)*(n+d+1+k) ∧
    ∀ p : ℕ, p.Prime → p ≤ n+k →
      carries p n k ≤ q.factorization p + carries p (n+d) k

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_four_R3.H2 := by
  intro h ⟨k,d,q,hk,hd,h6,h8,h12,hq,hs⟩
  refine ⟨k,d,hk,hd,h6,h8,h12,?_⟩
  let b := fun t : ℕ => (t+1).ascFactorial k
  let n := Nat.findGreatest (fun t => 4*b t ≤ b (t+d)) (k*d)
  let w := (n+1)*(n+d+1+k)
  obtain ⟨hl,hu⟩ := h k d hk hd
  obtain ⟨hw,hc⟩ := hs
  change 4*q*(k*d) ≤ w at hw
  change 4*b n ≤ b (n+d) at hl
  change b (n+d)*w < 4*b n*(w+k*d) at hu
  change b n ∣ b (n+d)
  have hchoose : (n+k).choose k ∣ q * (n+d+k).choose k := by
    apply (Nat.factorization_le_iff_dvd (Nat.choose_pos (Nat.le_add_left k n)).ne'
      (Nat.mul_pos hq (Nat.choose_pos (Nat.le_add_left k (n+d)))).ne').mp
    intro p
    by_cases hp : p.Prime
    · by_cases he : p ≤ n+k
      · rw [Nat.factorization_mul hq.ne' (Nat.choose_pos (Nat.le_add_left k (n+d))).ne',
          Finsupp.add_apply, Nat.factorization_choose' hp (Nat.lt_succ_self _),
          Nat.factorization_choose' hp (Nat.lt_succ_self _)]
        exact hc p hp he
      · rw [Nat.factorization_choose_eq_zero_of_lt (lt_of_not_ge he)]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _
  have hdiv : b n ∣ q * b (n+d) := by
    unfold b
    rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
      mul_left_comm q]
    exact Nat.mul_dvd_mul_left _ hchoose
  obtain ⟨a,ha⟩ := hdiv
  have hb : 0 < b n := Nat.ascFactorial_pos _ _
  have lower : 4*q ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ hb
    rw [← ha]
    exact (show b n * (4*q) = q * (4*b n) by ring).le.trans (Nat.mul_le_mul_left q hl)
  have upper : a < 4*q+1 := by
    apply (Nat.mul_lt_mul_left (show 0 < b n*w by unfold w; positivity)).mp
    calc
      b n*w*a = q*(b (n+d)*w) := by rw [← mul_assoc q, ha]; ring
      _ < q*(4*b n*(w+k*d)) := Nat.mul_lt_mul_of_pos_left hu hq
      _ = b n*w*(4*q) + b n*(4*q*(k*d)) := by ring
      _ ≤ b n*w*(4*q) + b n*w := Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _
      _ = b n*w*(4*q+1) := by ring
  refine ⟨4, Nat.eq_of_mul_eq_mul_left hq ?_⟩
  rw [ha, show a = 4*q by omega]
  ring

end OMA.R_Erdos686_erdos_686_variants_four_R3_H2_R1
