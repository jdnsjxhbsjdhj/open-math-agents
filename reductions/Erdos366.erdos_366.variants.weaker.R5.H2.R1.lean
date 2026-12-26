import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R5

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R5_H2_R1

/-- A cube may absorb a multiplier supported on its base. -/
def H1 : Prop :=
  ∀ a t : ℕ, t ∣ a ^ 2 → Nat.Full 3 (a ^ 3 * t)

/-- Search for a divisor of the smaller square representing the negative
inverse of its base cubed modulo the larger cube. The resulting quotient
must divide the larger square. The sign allows either ordering of the pair. -/
def H2 : Prop :=
  ∃ a b t : ℕ, 1 < a ∧ a < b ∧ 0 < t ∧ t ∣ a ^ 2 ∧
    ((b ^ 3 ∣ a ^ 3 * t + 1 ∧ (a ^ 3 * t + 1) / b ^ 3 ∣ b ^ 2) ∨
     (b ^ 3 ∣ a ^ 3 * t - 1 ∧ (a ^ 3 * t - 1) / b ^ 3 ∣ b ^ 2))

theorem absorb : H1 := by
  intro a t ht p hp
  obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have ha : p ∣ a := by
    rcases hprime.dvd_mul.mp hd with h | h
    · exact hprime.dvd_of_dvd_pow h
    · exact hprime.dvd_of_dvd_pow (h.trans ht)
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ha 3) t

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R5.H2 := by
  rintro h ⟨a, b, t, ha, _, ht, hd, hs⟩
  apply OMA.R_Erdos366_erdos_366_variants_weaker_R5.hyperelliptic_of_weaker
  have liftFull : ∀ x : ℕ, b ^ 3 ∣ x → x / b ^ 3 ∣ b ^ 2 → Nat.Full 3 x := by
    intro x hx hq
    simpa only [Nat.mul_div_cancel' hx] using h b (x / b ^ 3) hq
  have hlt : 1 < a ^ 3 * t := by
    have hc : 1 < a ^ 3 := one_lt_pow₀ ha (by decide)
    exact hc.trans_le (Nat.le_mul_of_pos_right _ ht)
  rcases hs with ⟨hx, hq⟩ | ⟨hx, hq⟩
  · exact ⟨a ^ 3 * t, by omega, h a t hd, liftFull _ hx hq⟩
  · refine ⟨a ^ 3 * t - 1, by omega, liftFull _ hx hq, ?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a ^ 3 * t)]
    exact h a t hd

end OMA.R_Erdos366_erdos_366_variants_weaker_R5_H2_R1
