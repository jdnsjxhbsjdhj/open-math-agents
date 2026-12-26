import OMAReductions.R_Erdos366_erdos_366_R3

namespace OMA.R_Erdos366_erdos_366_R3_H2_R1

/-- Products of two powers inherit the smaller fullness bound, even
when their bases share prime factors. -/
def H1 : Prop :=
  ∀ a b r s k : ℕ, k ≤ r → k ≤ s → Nat.Full k (a ^ r * b ^ s)

/-- Seek a square times a cube z for which the normalized third
cyclotomic value Φ₃(3z+1)/3 is also a square times a cube. -/
def H2 : Prop :=
  ∃ a b c d : ℕ, 0 < a ∧ 0 < b ∧
    3 * (a ^ 2 * b ^ 3) ^ 2 + 3 * (a ^ 2 * b ^ 3) + 1 = c ^ 2 * d ^ 3

theorem powers_full : H1 := by
  intro a b r s k hr hs p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hdvd with ha | hb
  · exact dvd_mul_of_dvd_left
      ((pow_dvd_pow p hr).trans (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow ha) r)) _
  · exact dvd_mul_of_dvd_right
      ((pow_dvd_pow p hs).trans (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hb) s)) _

/-- The two factors of 3 from t-1 and Φ₃(t) combine to a square.
This sufficient family restricts the upper neighbor to a cube t³. -/
theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_R3.H2 := by
  rintro hf ⟨a, b, c, d, ha, hb, he⟩
  apply OMA.R_Erdos366_erdos_366_R3.pell_of_erdos_366
  let z := a ^ 2 * b ^ 3
  change 3 * z ^ 2 + 3 * z + 1 = c ^ 2 * d ^ 3 at he
  have hz : 0 < z := by unfold z; positivity
  have hn : 0 < 9 * z * (c ^ 2 * d ^ 3) := by rw [← he]; positivity
  refine ⟨9 * z * (c ^ 2 * d ^ 3), hn, ?_, ?_⟩
  · rw [show 9 * z * (c ^ 2 * d ^ 3) = (3 * a * c) ^ 2 * (b * d) ^ 3 by
          unfold z
          ring]
    exact hf _ _ _ _ _ le_rfl (by decide)
  · rw [← he, show 9 * z * (3 * z ^ 2 + 3 * z + 1) + 1 = (3 * z + 1) ^ 3 by ring]
    simpa only [one_pow, mul_one] using hf (3 * z + 1) 1 3 3 3 le_rfl le_rfl

end OMA.R_Erdos366_erdos_366_R3_H2_R1
