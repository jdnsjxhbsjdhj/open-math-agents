import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1

namespace OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R2

open Nat Finset

/-- Complementary factorial identity. Start at m = 0 with Wilson's theorem.
Increasing m by one multiplies the first factorial by m+1 and divides the
second by p-1-m, its negative modulo p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ m : ℕ, m < p →
    (m ! : ZMod p) * ((p - 1 - m) ! : ZMod p) = -((-1 : ZMod p) ^ m)

/-- On arbitrarily large dyadic intervals the mean number of lower-half
indices hitting either forbidden residue is strictly below one.
Odd indices have just one forbidden residue, since the two signs coincide.
Counting indices charges a prime with several hits multiple times. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    let primes := (Icc X (2 * X)).filter Nat.Prime
    (∑ p ∈ primes, ((Icc 1 ((p - 1) / 2)).filter fun m =>
      (m ! : ZMod p) = -1 ∨ (m ! : ZMod p) = (-1 : ZMod p) ^ m).card) <
      primes.card

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_i_R1.H2 := by
  intro reflect bound N
  obtain ⟨X, hX, hcount⟩ := bound N
  let primes := (Icc X (2 * X)).filter Nat.Prime
  let hits := fun p : ℕ => (Icc 1 ((p - 1) / 2)).filter fun m =>
    (m ! : ZMod p) = -1 ∨ (m ! : ZMod p) = (-1 : ZMod p) ^ m
  change (∑ p ∈ primes, (hits p).card) < primes.card at hcount
  obtain ⟨p, hp, hz⟩ : ∃ p ∈ primes, (hits p).card = 0 := by
    by_contra! h
    apply (not_le_of_gt hcount)
    calc
      primes.card = ∑ _p ∈ primes, (1 : ℕ) := by simp
      _ ≤ _ := sum_le_sum fun q hq => Nat.one_le_iff_ne_zero.mpr (h q hq)
  obtain ⟨hr, hprime⟩ := mem_filter.mp hp
  refine ⟨p, hX.trans (mem_Icc.mp hr).1, hprime, ?_⟩
  intro n hn hnp hd
  have he : (n ! : ZMod p) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (n ! + 1) p).mpr hd
    rw [Nat.cast_add, Nat.cast_one] at h
    exact eq_neg_of_add_eq_zero_left h
  apply (Nat.ne_of_gt (show 0 < (hits p).card from ?_)) hz
  apply Finset.card_pos.mpr
  by_cases hlo : n ≤ (p - 1) / 2
  · exact ⟨n, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hlo⟩, Or.inl he⟩⟩
  · let m := p - 1 - n
    refine ⟨m, mem_filter.mpr ⟨mem_Icc.mpr (by unfold m; omega), Or.inr ?_⟩⟩
    have hm := reflect p hprime m (by unfold m; omega)
    rw [show p - 1 - m = n by unfold m; omega, he, mul_neg_one] at hm
    exact neg_injective hm

end OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R2
