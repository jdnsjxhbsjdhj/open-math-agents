import OMAReductions.R_Erdos1052_erdos_1052_R44

namespace OMA.R_Erdos1052_erdos_1052_R44_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R44

/-- Mersenne prime powers above 3 cannot receive their prime from the even block.
Indeed the exponent of 2 must be odd (otherwise 3 divides the prime power),
so the order of 2 modulo p is odd. -/
def H1 : Prop :=
  ∀ p e b a : ℕ, p.Prime → 3 < p → 0 < e →
    1 + p ^ e = 2 ^ b → ¬ p ∣ 1 + 2 ^ a

/-- Bound the odd divisors of the unitary sum of the odd part.
By balance its largest odd divisor is n / (2^a * (1 + 2^a)), a = v₂(n). -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    ∀ d : ℕ, Odd d →
      d ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) → d ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R44.H2 := by
  rintro hM ⟨C, hC⟩
  have hf := (Set.finite_Iic (C + 4 + C)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha hbal _ _ _
  have hn0 : n ≠ 0 := hn.2.ne'
  have ht : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, ?_, hn0⟩
    have hd := (padicValNat_dvd_iff_le hn0 (p := 2) (n := 1)).mpr (by omega)
    simpa using hd
  let S := n.primeFactors.erase 2
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  have hb : f 2 * (∏ p ∈ S, f p) = 2 * n :=
    (Finset.mul_prod_erase _ f ht).trans hbal
  have split : ∀ p : ℕ, ∃ k m : ℕ, Odd m ∧ f p = 2 ^ k * m :=
    fun p => Nat.exists_eq_two_pow_mul_odd (by unfold f; omega)
  choose k m hm he using split
  let T := S.filter fun p => C + 3 < p
  have hl : ∀ p ∈ T, 2 ≤ m p := by
    intro p hp
    obtain ⟨hs, hbig⟩ := mem_filter.mp hp
    have hmem := (mem_erase.mp hs).2
    have hp' := Nat.prime_of_mem_primeFactors hmem
    have hd := Nat.dvd_of_mem_primeFactors hmem
    have ho := hm p
    by_contra! hsmall
    have hone : m p = 1 := by obtain ⟨j,hj⟩ := ho; omega
    have hex := he p
    rw [hone, mul_one] at hex
    have hnot := hM p _ _ (n.factorization 2) hp' (by omega)
      (hp'.factorization_pos_of_dvd hn0 hd) hex
    have hd' : p ∣ f 2 * (∏ q ∈ S, f q) := by
      rw [hb]
      exact dvd_mul_of_dvd_right hd 2
    have hle := hC n hn ha p (hp'.odd_of_ne_two (by omega))
      ((hp'.dvd_mul.mp hd').resolve_left hnot)
    omega
  have hodd : Odd (∏ p ∈ T, m p) := by
    exact Finset.prod_induction m Odd (fun _ _ => Odd.mul) odd_one (fun p _ => hm p)
  have hdprod : (∏ p ∈ T, m p) ∣ ∏ p ∈ S, f p := by
    apply Dvd.dvd.trans _ (Finset.prod_dvd_prod_of_subset T S f (filter_subset _ S))
    apply Finset.prod_dvd_prod_of_dvd
    intro p _
    rw [he p]
    exact dvd_mul_left _ _
  have hpow : 2 ^ T.card ≤ C := by
    apply le_trans _ (hC n hn ha _ hodd hdprod)
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hl
  have hc := Nat.lt_two_pow_self (n := T.card)
  have hsub : n.primeFactors ⊆ range (C + 4) ∪ T := by
    intro p hp
    by_cases h : p < C + 4
    · exact mem_union_left _ (mem_range.mpr h)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨by omega, hp⟩, by omega⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at hcard
  refine hA (a := padicValNat 2 n) ?_
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr (by omega))
    ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R44_H2_R1
