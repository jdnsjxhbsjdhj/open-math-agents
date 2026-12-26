import OMAReductions.R_Erdos1052_erdos_1052_R38

namespace OMA.R_Erdos1052_erdos_1052_R38_H2_R1

open Finset OMA.R_Erdos1052_erdos_1052_R38

/-- Removing the full two-part gives an exact deficit equation. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 2 ∈ n.primeFactors → (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n →
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ m.primeFactors = n.primeFactors.erase 2 ∧
      (1 + 2 ^ n.factorization 2) * (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = 2 ^ n.factorization 2 * (2 * m)

/-- Bound the support of odd deficient numbers whose deficit divides twice
the number with quotient at least 17. The quotient need not be one plus
a power of two. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, 0 < m → Odd m → 4 ≤ m.primeFactors.card →
    (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) < 2 * m → (2 * m - (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p))) ∣ 2 * m →
    17 * (2 * m - (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p))) ≤ 2 * m → m.primeFactors.card ≤ K

lemma extract_odd : H1 := by
  intro n hn ht hs
  let S := n.primeFactors.erase 2
  have sub : S ⊆ n.primeFactors := erase_subset _ _
  let m := ∏ p ∈ S, p ^ n.factorization p
  have hm : m ≠ 0 := ppart_ne_zero sub
  have hp : m.primeFactors = S := primeFactors_ppart sub
  refine ⟨m, Nat.pos_of_ne_zero hm, ?_, hp, ?_⟩
  · rcases Nat.even_or_odd m with he | ho
    · exfalso
      have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hm⟩
      rw [hp] at hmem
      exact notMem_erase _ _ hmem
    · exact ho
  · have hprod : (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = ∏ p ∈ S, (1 + p ^ n.factorization p) := by
      rw [hp]
      refine prod_congr rfl fun p h => ?_
      have hf : m.factorization p = n.factorization p :=
        (factorization_ppart sub p).trans (if_pos h)
      rw [hf]
    have hn' : 2 ^ n.factorization 2 * m = n :=
      (mul_prod_erase _ (fun p => p ^ n.factorization p) ht).trans
        (prod_primeFactors_pow_self hn.ne')
    rw [hprod, show S = n.primeFactors.erase 2 from rfl,
      mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) ht]
    change (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = _
    rw [hs, mul_left_comm (2 ^ n.factorization 2) 2 m, hn']

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R38.H2 := by
  intro h1 ⟨K, h2⟩
  have hf := (Set.finite_Iic (K + 1)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha hs _ _ hc
  have he : 4 ≤ n.factorization 2 := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have ht : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  obtain ⟨m, hm, ho, hp, eq⟩ := h1 n hn.2 ht hs
  have card : m.primeFactors.card = n.primeFactors.card - 1 := by
    rw [hp, card_erase_of_mem ht]
  let b := 2 ^ n.factorization 2
  have hb : 16 ≤ b := Nat.pow_le_pow_right (by decide : 0 < 2) he
  change (1 + b) * (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) = b * (2 * m) at eq
  have lt : (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p)) < 2 * m := by
    by_contra! h
    have := Nat.mul_le_mul_left (1 + b) h
    nlinarith
  have hd : (1 + b) * (2 * m - (∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p))) = 2 * m := by
    rw [Nat.mul_sub, eq, add_mul, one_mul]
    omega
  have hk := h2 m hm ho (by omega) lt
    ⟨1 + b, by rw [mul_comm _ (1 + b), hd]⟩
    ((Nat.mul_le_mul_right _ (show 17 ≤ 1 + b by omega)).trans_eq hd)
  apply hA
  exact Set.mem_image_of_mem _ (Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr (show n.primeFactors.card ≤ K + 1 by omega)) ⟨hn, rfl⟩)

end OMA.R_Erdos1052_erdos_1052_R38_H2_R1
