import OMAReductions.R_Erdos1052_erdos_1052_R32

namespace OMA.R_Erdos1052_erdos_1052_R32_H2_R1

open Finset

/-- A local counting inequality for the product identity alone. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    n.primeFactors.card ≤ (n.primeFactors.filter fun p => p ≠ 3 ∧ ¬ 3 ∣ 1 + p ^ n.factorization p).card + padicValNat 3 n + 1

/-- Bound only the number of prime powers congruent to one modulo three. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n → (n.primeFactors.filter fun p => p ≠ 3 ∧ ¬ 3 ∣ 1 + p ^ n.factorization p).card ≤ B

/-- For multiples of three, control the exponent of three at each fixed
neutral count. No uniformity in the count is required. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n → 3 ∣ n → (n.primeFactors.filter fun p => p ≠ 3 ∧ ¬ 3 ∣ 1 + p ^ n.factorization p).card = k → padicValNat 3 n ≤ C

lemma local_count : H1 := by
  intro n hn hprod
  let D := n.primeFactors.filter fun p => 3 ∣ 1 + p ^ n.factorization p
  have hdD : ∀ p ∈ D, 3 ∣ 1 + p ^ n.factorization p := fun p hp => (mem_filter.mp hp).2
  have hd : 3 ^ D.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hdD).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  have h3 : Nat.Prime 3 := by decide
  have hc : D.card ≤ padicValNat 3 n := by
    apply (padicValNat_dvd_iff_le hn.ne').mp
    exact (h3.coprime_iff_not_dvd.mpr (by decide : ¬ 3 ∣ 2)).pow_left D.card |>.dvd_of_dvd_mul_left hd
  have hs : n.primeFactors ⊆ insert 3 ((n.primeFactors.filter fun p => p ≠ 3 ∧ ¬ 3 ∣ 1 + p ^ n.factorization p) ∪ D) := by
    intro p hp
    by_cases he : p = 3
    · simp [he]
    apply mem_insert_of_mem
    by_cases hd' : 3 ∣ 1 + p ^ n.factorization p
    · exact mem_union_right _ (mem_filter.mpr ⟨hp, hd'⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hp, he, hd'⟩)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left hc _)) 1))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R32.H2 := by
  intro hcount ⟨B, hb⟩ hthree
  choose C hc using hthree
  let M := B + (range (B + 1)).sup C + 1
  have hf := (Set.finite_Iic M).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R32.finite_card_primeFactors k
  obtain ⟨A, ha⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn h4 hprod _
  have hk := hb n hn h4
  have hv : padicValNat 3 n ≤ (range (B + 1)).sup C := by
    by_cases hd : 3 ∣ n
    · exact (hc _ n hn h4 hd rfl).trans
        (Finset.le_sup (f := C) (mem_range.mpr (Nat.lt_succ_of_le hk)))
    · rw [padicValNat.eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  have hm : n.primeFactors.card ≤ M :=
    (hcount n hn.2 hprod).trans (Nat.add_le_add_right (Nat.add_le_add hk hv) 1)
  exact ha ⟨n, Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hm) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R32_H2_R1
