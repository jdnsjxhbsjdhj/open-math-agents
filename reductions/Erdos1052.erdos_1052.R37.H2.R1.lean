import OMAReductions.R_Erdos1052_erdos_1052_R37

namespace OMA.R_Erdos1052_erdos_1052_R37_H2_R1

open Finset

/-- An odd prime supplied by the even block cannot return solely to 2,
except for the pair of primes 2 and 3. -/
def H1 : Prop :=
  ∀ p e a k : ℕ, p.Prime → 3 < p → 0 < e →
    p ∣ 1 + 2 ^ a → 1 + p ^ e ≠ 2 ^ k

/-- Sparsity problem for the odd part of the divisibility graph.
The bound ignores all edges entering or leaving 2. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n → 4 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ((((n.primeFactors.erase 2) ×ˢ (n.primeFactors.erase 2))).filter fun z => z.2 ∣ 1 + z.1 ^ n.factorization z.1).card ≤ B

theorem obstruction : H1 := by
  intro p e a k hp h3 he hd eq
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | hk
  · rw [pow_add] at eq
    have hl : 2 < 2 ^ t := by
      have : p ≤ p ^ e := Nat.le_self_pow he.ne' p
      by_contra! hle
      have hmul : 2 ^ t * 2 ^ t ≤ 2 * 2 := Nat.mul_le_mul hle hle
      omega
    have hf : (2 ^ t - 1) * (2 ^ t + 1) = p ^ e := by
      rw [Nat.sub_mul, one_mul, Nat.mul_add, Nat.mul_one]
      omega
    have aux : ∀ d : ℕ, 1 < d → d ∣ p ^ e → p ∣ d := by
      intro d h ddiv
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ddiv
      exact dvd_pow_self _ (by rintro rfl; simp at h)
    have h₁ := aux (2 ^ t - 1) (by omega) (by rw [← hf]; exact dvd_mul_right _ _)
    have h₂ := aux (2 ^ t + 1) (by omega) (by rw [← hf]; exact dvd_mul_left _ _)
    have h := Nat.le_of_dvd (show 0 < (2 ^ t + 1) - (2 ^ t - 1) by omega)
      (Nat.dvd_sub h₂ h₁)
    omega
  · have h₁ : (2 : ZMod p) ^ a = -1 := by
      have h := (ZMod.natCast_eq_zero_iff _ p).mpr hd
      push_cast at h
      exact eq_neg_of_add_eq_zero_right h
    have h₂ : (2 : ZMod p) ^ k = 1 := by
      have h := congrArg (Nat.cast : ℕ → ZMod p) eq
      push_cast at h
      simpa [he.ne'] using h.symm
    have h : (-1 : ZMod p) = 1 := by
      calc
        _ = ((2 : ZMod p) ^ a) ^ k := by rw [h₁, hk.neg_one_pow]
        _ = 1 := by rw [pow_right_comm, h₂, one_pow]
    have hz : ((2 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]
      exact neg_eq_iff_add_eq_zero.mp h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ p).mp hz)
    omega

lemma cover (h : H1) (n : ℕ) (hn : 0 < n)
    (bal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    n.primeFactors ⊆ insert 2 (insert 3
      (((((n.primeFactors.erase 2) ×ˢ (n.primeFactors.erase 2))).filter fun z => z.2 ∣ 1 + z.1 ^ n.factorization z.1).image Prod.fst ∪ ((((n.primeFactors.erase 2) ×ˢ (n.primeFactors.erase 2))).filter fun z => z.2 ∣ 1 + z.1 ^ n.factorization z.1).image Prod.snd)) := by
  intro p hp
  simp only [mem_insert, mem_union]
  by_cases h2 : p = 2
  · exact Or.inl h2
  by_cases h3 : p = 3
  · exact Or.inr (Or.inl h3)
  refine Or.inr (Or.inr ?_)
  have pp := Nat.prime_of_mem_primeFactors hp
  have dp := Nat.dvd_of_mem_primeFactors hp
  have pm := mem_erase.mpr ⟨h2, hp⟩
  have d : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [bal]
    exact dvd_mul_of_dvd_right dp _
  obtain ⟨q, hq, dq⟩ := (pp.prime.dvd_finsetProd_iff _).mp d
  by_cases eq : q = 2
  · subst q
    left
    let m := 1 + p ^ n.factorization p
    have dm : m ∣ 2 * n := by
      rw [← bal]
      exact dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    have ex : ∃ r ∈ m.primeFactors, r ≠ 2 := by
      by_contra! bad
      have sub : m.primeFactors ⊆ ({2} : Finset ℕ) :=
        fun r hr => mem_singleton.mpr (bad r hr)
      have dvd : m ∣ 2 ^ m.factorization 2 := by
        have hm : m ≠ 0 := by unfold m; omega
        have dd := prod_dvd_prod_of_subset m.primeFactors {2}
          (fun r => r ^ m.factorization r) sub
        rw [OMA.R_Erdos1052_erdos_1052_R37.prod_primeFactors_pow_self hm,
          prod_singleton] at dd
        exact dd
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
      exact h p _ _ k pp (by have := pp.two_le; omega)
        (pp.factorization_pos_of_dvd hn.ne' dp) dq hk
    obtain ⟨r, hr, hr2⟩ := ex
    have pr := Nat.prime_of_mem_primeFactors hr
    have dr := Nat.dvd_of_mem_primeFactors hr
    have rn := (pr.dvd_mul.mp (dr.trans dm)).resolve_left
      (fun hd => hr2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp hd))
    have rm := mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨pr, rn, hn.ne'⟩⟩
    exact mem_image.mpr ⟨(p,r), mem_filter.mpr ⟨mem_product.mpr ⟨pm,rm⟩, dr⟩, rfl⟩
  · exact Or.inr (mem_image.mpr ⟨(q,p), mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_erase.mpr ⟨eq,hq⟩,pm⟩, dq⟩, rfl⟩)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R37.H2 := by
  intro h ⟨B, hb⟩
  have fin := (Set.finite_Iic (2 * B + 2 : ℕ)).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R37.finite_card_primeFactors k
  obtain ⟨A, ha⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hv bal _ _
  have he := hb n hn.2 (by rw [Nat.factorization_def n Nat.prime_two]; exact hv) bal
  have hc : n.primeFactors.card ≤ 2 * B + 2 := by
    apply (card_le_card (cover h n hn.2 bal)).trans
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_union_le _ _).trans
    rw [two_mul]
    exact Nat.add_le_add (card_image_le.trans he) (card_image_le.trans he)
  exact ha ⟨n, Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr hc) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R37_H2_R1
