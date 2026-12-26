import OMAReductions.R_Erdos1052_erdos_1052_R46

namespace OMA.R_Erdos1052_erdos_1052_R46_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R46

/-- At most T prime factors can lie below T. Charge each of them a factor T. -/
def H1 : Prop :=
  ∀ n T : ℕ, 0 < n → 1 ≤ T →
    T ^ n.primeFactors.card ≤ T ^ T * n

/-- Exponential size estimate in the number of distinct primes.
Equivalently, the full prime-power blocks have bounded geometric mean. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ p ∈ n.primeFactors, 7 ∣ n.factorization p →
      ∃ r ∈ n.primeFactors, r % 14 = 1 ∧ 29 ≤ r ∧ r ∣ 1 + p ^ n.factorization p) →
    n ≤ C ^ n.primeFactors.card

theorem counting : H1 := by
  intro n T hn hT
  let s := n.primeFactors.filter (fun p => T ≤ p)
  have sub : s ⊆ n.primeFactors := filter_subset _ _
  have cover : n.primeFactors ⊆ range T ∪ s := by
    intro p hp
    rcases lt_or_ge p T with h | h
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)
  have hc := (card_le_card cover).trans (card_union_le _ _)
  rw [card_range] at hc
  have hd : (∏ p ∈ s, p ^ n.factorization p) ∣ n := by
    have h := prod_dvd_prod_of_subset s n.primeFactors (fun p => p ^ n.factorization p) sub
    rw [prod_primeFactors_pow_self hn.ne'] at h
    exact h
  calc
    T ^ n.primeFactors.card ≤ T ^ (T + s.card) := Nat.pow_le_pow_right hT hc
    _ = T ^ T * T ^ s.card := pow_add _ _ _
    _ ≤ T ^ T * n := by
      apply Nat.mul_le_mul_left
      apply le_trans _ (Nat.le_of_dvd hn hd)
      rw [← prod_const]
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro p hp
      have he : n.factorization p ≠ 0 := by
        exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact sub hp)
      exact (mem_filter.mp hp).2.trans (Nat.le_self_pow he p)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R46.H2 := by
  rintro hcount ⟨C, hC, hg⟩
  let K := (2 * C) ^ (2 * C)
  have hf := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha hb hr
  have hu := hg n hn ha hb hr
  have hl := hcount n (2 * C) hn.2 (by omega)
  rw [mul_pow] at hl
  have hk : 2 ^ n.primeFactors.card ≤ K := by
    exact le_of_mul_le_mul_right (hl.trans (Nat.mul_le_mul_left K hu)) (by positivity)
  have hc : n.primeFactors.card ≤ K :=
    Nat.lt_two_pow_self.le.trans hk
  apply hA
  exact Set.mem_image_of_mem _ (Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hc) ⟨hn, rfl⟩)

end OMA.R_Erdos1052_erdos_1052_R46_H2_R1
