import OMAReductions.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1

namespace OMA.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1_H1_R1

/-- Search with one-sided local tests at primes up to b and a size cutoff.
At 5 we require at least two additional carries. -/
def H1 : Prop :=
  let carries (p n r : ℕ) : ℕ :=
    ((Finset.Ico 1 (Nat.log p n + 1)).filter fun i =>
      p ^ i ≤ r % p ^ i + (n - r) % p ^ i).card
  ∃ r ≥ 3, ∃ a b : ℕ, r ≤ a ∧ a + r ≤ b ∧
    b.choose r < 50 * a.choose r ∧
    ∀ p : ℕ, p.Prime → p ≤ b →
      carries p a r + (if p = 5 then 2 else 0) ≤ carries p b r

/-- Kummer's divisibility criterion with an extra prime power. -/
def H2 : Prop :=
  let carries (p n r : ℕ) : ℕ :=
    ((Finset.Ico 1 (Nat.log p n + 1)).filter fun i =>
      p ^ i ≤ r % p ^ i + (n - r) % p ^ i).card
  ∀ r a b q e : ℕ, r ≤ a → a ≤ b → q.Prime → q ≤ b →
    (∀ p : ℕ, p.Prime → p ≤ b →
      carries p a r + (if p = q then e else 0) ≤ carries p b r) →
    q ^ e * a.choose r ∣ b.choose r

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1.H1 := by
  rintro ⟨r, hr, a, b, ha, hab, hsize, hlocal⟩ hdiv
  have hb : 0 < b.choose r := Nat.choose_pos (by omega)
  obtain ⟨d, hd⟩ := hdiv r a b 5 2 ha (by omega) (by decide) (by omega) hlocal
  have heq : b.choose r = 25 * a.choose r := by
    change b.choose r = 25 * a.choose r * d at hd
    rcases d with _ | _ | d
    · simp [hd] at hb
    · simpa using hd
    · have h := Nat.mul_le_mul_left (25 * a.choose r) (show 2 ≤ d + 1 + 1 by omega)
      omega
  cases r with
  | zero => omega
  | succ k =>
    have hprod : b.choose k * (b - k) = 25 * a.choose k * (a - k) := by
      rw [← Nat.choose_succ_right_eq, heq, mul_assoc, Nat.choose_succ_right_eq,
        mul_assoc]
    have hstrict : a.choose k < b.choose k := by
      apply lt_of_lt_of_le _ (Nat.choose_le_choose k (show a + 1 ≤ b by omega))
      cases k with
      | zero => omega
      | succ j =>
        rw [Nat.choose_succ_succ]
        have := Nat.choose_pos (show j ≤ a by omega)
        simpa only [Nat.succ_eq_add_one] using (Nat.lt_add_of_pos_left this : a.choose (j + 1) < a.choose j + a.choose (j + 1))
    refine ⟨k, by omega, a, b, ha, hab, ?_, ?_, a.choose (k + 1), 0, 1, by simp, ?_⟩
    · apply lt_of_mul_lt_mul_left' (a := a.choose k)
      calc
        _ < b.choose k * (b - k) := Nat.mul_lt_mul_of_pos_right hstrict (by omega)
        _ = _ := by rw [hprod]; ring
    · apply lt_of_mul_lt_mul_right' (a := b - k)
      rw [hprod]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := Nat.choose_pos (show k ≤ a by omega); omega)
    · simpa [mul_comm] using heq

end OMA.R_Erdos686_erdos_686_variants_twenty_five_R1_H2_R1_H1_R1
