import OMAReductions.R_Erdos17_erdos_17_R2_H3_R1

namespace OMA.R_Erdos17_erdos_17_R2_H3_R1_H1_R1

/-- Additive covering by translates of the small primes. No primality
condition at the block scale enters this problem. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ m ≥ M, ∃ D : Finset ℕ, 0 ∈ D ∧ D.card ≤ m ∧
    (∀ q : ℕ, q.Prime → ∃ a < q, ∀ d ∈ D, d % q ≠ a) ∧ (∀ d ∈ D, d ≤ (Nat.log2 ((2 ^ (m ^ 2) : ℕ) ^ 4) + 1) ^ 3) ∧
    ∀ t : ℕ, 3 ≤ t → t ≤ (Nat.log2 ((2 ^ (m ^ 2) : ℕ) ^ 4) + 1) ^ 3 → Odd t → ¬ t.Prime →
      ∃ d ∈ D, ∃ r : ℕ, r.Prime ∧ t = d + r

/-- Uniform lower bound for prime tuples of growing order. The loss
m^4 per shift allows slack over the logarithm of the block scale. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, ∀ D : Finset ℕ, D.card ≤ m → (∀ q : ℕ, q.Prime → ∃ a < q, ∀ d ∈ D, d % q ≠ a) →
    (∀ d ∈ D, d ≤ (Nat.log2 ((2 ^ (m ^ 2) : ℕ) ^ 4) + 1) ^ 3) →
    ∃ A : Finset ℕ, (2 ^ (m ^ 2) : ℕ) ^ 4 ≤ A.card * (m ^ 4) ^ D.card ∧
      ∀ p ∈ A, (2 ^ (m ^ 2) : ℕ) ^ 4 ≤ p ∧ p ≤ 2 * (2 ^ (m ^ 2) : ℕ) ^ 4 ∧
        ∀ d ∈ D, (p - d).Prime

/-- Elementary exponential dominance, independent of both prime problems. -/
def H3 : Prop :=
  ∃ M : ℕ, ∀ m ≥ M, 4 * (m ^ 4) ^ m < (2 ^ (m ^ 2) : ℕ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos17_erdos_17_R2_H3_R1.H1 := by
  rintro hcover ⟨B, hcount⟩ ⟨C, hloss⟩ N
  obtain ⟨m, hm, D, hz, hsize, hadm, hwidth, hrep⟩ :=
    hcover (max (max B C) (N + 1))
  obtain ⟨A, hcard, hprime⟩ := hcount m (by omega) D hsize hadm hwidth
  have hscale : m < (2 ^ (m ^ 2) : ℕ) := by
    have hs : m ≤ m ^ 2 := by nlinarith
    exact lt_of_le_of_lt hs (Nat.lt_two_pow_self)
  refine ⟨(2 ^ (m ^ 2) : ℕ), by omega, A, ?_, ?_⟩
  · have hmpos : 0 < m := by omega
    have hpow : (m ^ 4) ^ D.card ≤ (m ^ 4) ^ m :=
      Nat.pow_le_pow_right (by positivity) hsize
    have hsmall := lt_of_le_of_lt (Nat.mul_le_mul_left 4 hpow) (hloss m (by omega))
    by_contra! h
    have hbad : (2 ^ (m ^ 2) : ℕ) ^ 4 < (2 ^ (m ^ 2) : ℕ) ^ 4 := calc
      _ ≤ A.card * (m ^ 4) ^ D.card := hcard
      _ ≤ 4 * (2 ^ (m ^ 2) : ℕ) ^ 3 * (m ^ 4) ^ D.card := Nat.mul_le_mul_right _ h
      _ = (2 ^ (m ^ 2) : ℕ) ^ 3 * (4 * (m ^ 4) ^ D.card) := by ring
      _ < (2 ^ (m ^ 2) : ℕ) ^ 3 * (2 ^ (m ^ 2) : ℕ) :=
        Nat.mul_lt_mul_of_pos_left hsmall (pow_pos (by omega) _)
      _ = _ := by ring
    exact (lt_irrefl _ hbad)
  · intro p hp
    obtain ⟨hlo, hhi, hd⟩ := hprime p hp
    refine ⟨hlo, hhi, by simpa using hd 0 hz, ?_⟩
    intro t ht hw htp ho hc
    obtain ⟨d, hD, r, hr, he⟩ := hrep t ht hw ho hc
    exact ⟨r, hr, by rw [show p - t + r = p - d by omega]; exact hd d hD, by omega⟩

end OMA.R_Erdos17_erdos_17_R2_H3_R1_H1_R1
