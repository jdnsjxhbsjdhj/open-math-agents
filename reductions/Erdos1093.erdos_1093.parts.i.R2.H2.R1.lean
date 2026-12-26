import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R2

namespace OMA.R_Erdos1093_erdos_1093_parts_i_R2_H2_R1

open Finset

-- Kummer's no-carry criterion, restricted to the relevant prime powers.
def H1 : Prop :=
  ∀ n k p : ℕ, k ≤ n → p.Prime →
    (∀ a : ℕ, 1 ≤ a → a ≤ Nat.log p n →
      k % p ^ a + (n - k) % p ^ a < p ^ a) → ¬ p ∣ n.choose k

-- Look for an isolated shifted divisor in a weighted Pascal row.
def H2 : Prop :=
  ∀ B : ℕ, ∃ n k : ℕ, B < n ∧ 3 ≤ k ∧ 2 * k ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ k → ∀ a : ℕ, 1 ≤ a → a ≤ Nat.log p n →
      k % p ^ a + (n - k) % p ^ a < p ^ a) ∧
    ∃! i : ℕ, i < k ∧ n - i ∣ k.choose i * (k - i)

lemma no_carry : H1 := by
  intro n k p hkn hp h hd
  have hx := hp.factorization_pos_of_dvd (Nat.choose_pos hkn).ne' hd
  rw [Nat.factorization_choose hp hkn (Nat.lt_succ_self _), card_pos] at hx
  obtain ⟨a, ha⟩ := hx
  rw [mem_filter, mem_Ico] at ha
  exact (h a ha.1.1 (Nat.le_of_lt_succ ha.1.2)).not_ge ha.2

lemma divisor_iff {n k i : ℕ} (hkn : k ≤ n) (hi : i < k)
    (hc : ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) :
    n - i ∣ k.choose i * (k - i) ↔
      ∀ p : ℕ, p.Prime → p ∣ n - i → p ≤ k := by
  constructor
  · intro hd p hp hpd
    rcases hp.dvd_mul.mp (hpd.trans hd) with h | h
    · apply hp.dvd_factorial.mp
      rw [← Nat.choose_mul_factorial_mul_factorial hi.le]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    · exact (Nat.le_of_dvd (by omega : 0 < k - i) h).trans (Nat.sub_le _ _)
  · intro hs
    have cop : (n - i).Coprime (n.choose k) :=
      Nat.coprime_of_dvd' fun p hp hd he => False.elim <| (hc p hp he).not_ge (hs p hp hd)
    apply cop.dvd_of_dvd_mul_left
    rw [← mul_assoc, Nat.choose_mul hi.le, mul_assoc]
    apply dvd_mul_of_dvd_right
    have e := Nat.add_one_mul_choose_eq (n - i - 1) (k - i - 1)
    rw [show n - i - 1 + 1 = n - i by omega,
        show k - i - 1 + 1 = k - i by omega] at e
    exact ⟨_, e.symm⟩

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_i_R2.H2 := by
  intro h1 h2 hf
  obtain ⟨b, hb⟩ := hf.bddAbove
  obtain ⟨n, k, hn, hk, hnk, hr, i, ⟨hi, hd⟩, hu⟩ := h2 (b * 2 ^ b + b)
  have hc : ∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p := by
    intro p hp hdv
    exact lt_of_not_ge fun h => h1 n k p (by omega) hp (hr p hp h) hdv
  have hs := (divisor_iff (by omega : k ≤ n) hi hc).mp hd
  have hip : 0 < i := by
    by_contra! h
    have : i = 0 := by omega
    subst i
    exact OMA.R_Erdos1093_erdos_1093_parts_i_R2.no_smooth_zero (by omega) hnk
      (by simpa using hs) hc
  have hil : i + 1 < k := by
    by_contra! h
    have : i = k - 1 := by omega
    rw [this] at hs
    exact OMA.R_Erdos1093_erdos_1093_parts_i_R2.no_smooth_last (by omega) hnk hs hc
  have hkb : k ≤ b := by
    apply hb
    refine ⟨hk, n, i, hnk, hip, hil, hs, ?_, hc⟩
    intro j hj hji
    by_contra! h
    apply hji
    apply hu
    refine ⟨hj, (divisor_iff (by omega : k ≤ n) hj hc).mpr ?_⟩
    intro p hp hdv
    exact le_of_not_gt fun hlt => h p hp hlt hdv
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos hi.le) (Nat.sub_pos_of_lt hi)) hd
  have hpow : k.choose i ≤ 2 ^ b :=
    (Nat.choose_le_two_pow k i).trans (Nat.pow_le_pow_right (by decide) hkb)
  have ht := hle.trans (Nat.mul_le_mul hpow (show k - i ≤ b by omega))
  rw [mul_comm] at ht
  omega

end OMA.R_Erdos1093_erdos_1093_parts_i_R2_H2_R1
