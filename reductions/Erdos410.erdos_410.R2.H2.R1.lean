import OMAReductions.R_Erdos410_erdos_410_R2

namespace OMA.R_Erdos410_erdos_410_R2_H2_R1

open ArithmeticFunction Finset

/-- Static divisor estimate. For a multiple x of r!, the complementary divisors
x/d for 1 ≤ d ≤ r contribute x times the r-th harmonic number. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ r : ℕ, ∀ x : ℕ, r.factorial ∣ x → B * x ≤ sigma 1 x

/-- A sufficient recurrence conjecture. The density bound is uniform in r,
while the onset time may depend on r. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ c : ℕ, ∀ r : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    k ≤ c * ((range k).filter fun i => r.factorial ∣ (sigma 1)^[i] n).card

lemma nondecreasing (x : ℕ) : x ≤ sigma 1 x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [sigma_one_apply]
  exact single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl x, hx⟩)

lemma accumulate (n r B : ℕ) (hn : 1 < n)
    (hb : ∀ x : ℕ, r.factorial ∣ x → B * x ≤ sigma 1 x) (k : ℕ) :
    B ^ ((range k).filter fun i => r.factorial ∣ (sigma 1)^[i] n).card ≤ (sigma 1)^[k] n := by
  induction k with
  | zero => simpa  using hn.le
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [range_add_one, filter_insert]
    split
    · rename_i h
      rw [card_insert_of_notMem (by simp), pow_succ']
      exact (Nat.mul_le_mul_left B ih).trans (hb _ h)
    · exact ih.trans (nondecreasing _)

theorem main : H1 → H2 → OMA.R_Erdos410_erdos_410_R2.H2 := by
  intro h₁ h₂ n hn M
  obtain ⟨c, hc⟩ := h₂ n hn
  obtain ⟨r, hr⟩ := h₁ ((M + 1) ^ c)
  obtain ⟨K, hK⟩ := hc r
  refine ⟨K, fun k hk => ?_⟩
  calc
    M ^ k ≤ (M + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ M) k
    _ ≤ (M + 1) ^ (c * ((range k).filter fun i => r.factorial ∣ (sigma 1)^[i] n).card) :=
      Nat.pow_le_pow_right (Nat.succ_pos M) (hK k hk)
    _ ≤ (sigma 1)^[k] n := by
      rw [pow_mul]
      exact accumulate n r _ hn hr k

end OMA.R_Erdos410_erdos_410_R2_H2_R1
