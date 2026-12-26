import OMAReductions.R_Erdos1052_erdos_1052_R35

namespace OMA.R_Erdos1052_erdos_1052_R35_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R35

/-- Local obstruction from the supplementary law for 2. For p = 7 mod 8,
2 is a square and the subgroup of squares has odd order, excluding -1.
The other odd residue classes cannot have a power equal to 7 mod 8. -/
def H1 : Prop :=
  ∀ p a e : ℕ, Nat.Prime p → p ∣ 1 + 2 ^ a → ¬ 8 ∣ 1 + p ^ e

/-- Bound only the odd divisors of individual increments on the odd side
of the balance equation. Their powers of two and the number of factors
are unrestricted. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ) (e : ℕ → ℕ), 4 ≤ a →
    (∀ p ∈ S, Nat.Prime p ∧ Odd p ∧ 0 < e p) →
    (1 + 2 ^ a) * (∏ p ∈ S, (1 + p ^ e p)) =
      2 ^ (a + 1) * (∏ p ∈ S, p ^ e p) →
    ∀ p ∈ S, ∀ d : ℕ, Odd d → d ∣ 1 + p ^ e p → d ≤ B

lemma small_increment (x B : ℕ) (hx : ¬ 8 ∣ x)
    (hb : ∀ d : ℕ, Odd d → d ∣ x → d ≤ B) : x ≤ 4 * B := by
  by_cases h4 : 4 ∣ x
  · obtain ⟨k, rfl⟩ := h4
    have := hb k (by rw [Nat.odd_iff]; omega) (dvd_mul_left _ _)
    omega
  by_cases h2 : 2 ∣ x
  · obtain ⟨k, rfl⟩ := h2
    have := hb k (by rw [Nat.odd_iff]; omega) (dvd_mul_left _ _)
    omega
  have := hb x (by rw [Nat.odd_iff]; omega) dvd_rfl
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R35.H2 := by
  intro localLaw ⟨B, bound⟩
  have hf := (Set.finite_Iic (4 * B + 3)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha hprod _ _ _
  have hn0 : n ≠ 0 := hn.2.ne'
  let a := padicValNat 2 n
  let S := n.primeFactors.erase 2
  have he : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ht : 2 ∈ n.primeFactors := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hd : 2 ^ 1 ∣ n := (padicValNat_dvd_iff_le hn0).mpr (by omega)
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by simpa using hd, hn0⟩
  have hs : ∀ p ∈ S, Nat.Prime p ∧ Odd p ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hne, hm⟩ := mem_erase.mp hp
    have hpr := Nat.prime_of_mem_primeFactors hm
    exact ⟨hpr, hpr.odd_of_ne_two hne, hpr.factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hm)⟩
  have eq : (1 + 2 ^ a) * (∏ p ∈ S, (1 + p ^ n.factorization p)) =
      2 ^ (a + 1) * (∏ p ∈ S, p ^ n.factorization p) := by
    unfold S
    rw [← he, mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) ht,
      hprod, pow_succ', mul_assoc, mul_prod_erase _ (fun p => p ^ n.factorization p) ht,
      prod_primeFactors_pow_self hn0]
  have hb := bound a S n.factorization ha hs eq
  have sub : n.primeFactors ⊆ range (4 * B + 3) := by
    intro p hp
    rw [mem_range]
    by_cases ht' : p = 2
    · omega
    have hm : p ∈ S := mem_erase.mpr ⟨ht', hp⟩
    obtain ⟨pr, ho, hpos⟩ := hs p hm
    have hdiv : p ∣ (1 + 2 ^ a) * (∏ q ∈ S, (1 + q ^ n.factorization q)) := by
      rw [eq]
      exact dvd_mul_of_dvd_right ((dvd_pow_self p hpos.ne').trans
        (dvd_prod_of_mem (fun q => q ^ n.factorization q) hm)) _
    rcases pr.dvd_mul.mp hdiv with hroot | hother
    · have hle := small_increment _ B (localLaw p a _ pr hroot) (hb p hm)
      have := Nat.le_self_pow hpos.ne' p
      omega
    · obtain ⟨q, hq, hd⟩ := (pr.prime.dvd_finsetProd_iff _).mp hother
      have := hb q hq p ho hd
      omega
  apply hA
  refine ⟨n, ?_, rfl⟩
  exact Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr (by simpa using card_le_card sub)) ⟨hn, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R35_H2_R1
