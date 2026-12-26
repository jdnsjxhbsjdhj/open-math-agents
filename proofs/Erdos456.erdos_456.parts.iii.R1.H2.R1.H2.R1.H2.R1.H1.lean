import OMAReductions.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos456.erdos_456.parts.iii.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos456.erdos_456.parts.iii.R1.H2.R1.H2.R1.H2.R1
-- Credit: @mattdax
-- H1 := ∀ X : ℕ, X ≤ 300 → ∃ B : ℕ, X ≤ B ∧     ∀ n : ℕ, (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (n * (2 * n + 1) * (8 * n + 1))) →       (∀ k : ℕ, (∀ p : ℕ, p.Prime → p ≤ B → ¬ p ∣ (k * (2 * k + 1) * (8 * k + 1))) → n ≤ k) →       8 * n + 1 ≤ B ^ 2

/-!
For every threshold up to 300, take B = 300. The three primes arising from 431
all exceed B, so the least admissible input is at most 431.
-/
private theorem safe (p : ℕ) (hp : p.Prime) (hle : p ≤ 300) :
    ¬ p ∣ 431 * (2 * 431 + 1) * (8 * 431 + 1) := by
  change ¬ p ∣ 431 * 863 * 3449
  rw [hp.dvd_mul, hp.dvd_mul,
    Nat.dvd_prime_two_le (by norm_num : Nat.Prime 431) hp.two_le,
    Nat.dvd_prime_two_le (by norm_num : Nat.Prime 863) hp.two_le,
    Nat.dvd_prime_two_le (by norm_num : Nat.Prime 3449) hp.two_le]
  omega

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro X hX
  refine ⟨300, hX, ?_⟩
  intro n _ hleast
  have hn : n ≤ 431 := hleast 431 safe
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hn) 1).trans (by decide)
