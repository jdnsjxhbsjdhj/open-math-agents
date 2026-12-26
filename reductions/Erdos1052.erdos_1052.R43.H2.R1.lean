import OMAReductions.R_Erdos1052_erdos_1052_R43

namespace OMA.R_Erdos1052_erdos_1052_R43_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R43

/-- Each odd block contributes at least one factor of two. -/
def H1 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ 0 < e p) → 2 ^ P.card ∣ (∏ p ∈ P, (1 + p ^ e p))

theorem parity : H1 := by
  intro P e h
  rw [← prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  obtain ⟨hpr, hn, _⟩ := h p hp
  rw [add_comm, ← even_iff_two_dvd]
  exact ((hpr.odd_of_ne_two hn).pow).add_one

/-- A separation estimate below abundance two for large odd supports.
Only the odd part of the shifted product must divide the original product.
No prescribed power of two or exact abundance equation is assumed. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (P : Finset ℕ) (e : ℕ → ℕ), (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ 0 < e p) → K ≤ P.card →
    (∃ b : ℕ, (∏ p ∈ P, (1 + p ^ e p)) ∣ 2 ^ b * (∏ p ∈ P, p ^ e p)) →
    (∏ p ∈ P, (1 + p ^ e p)) < 2 * (∏ p ∈ P, p ^ e p) →
    2 * (∏ p ∈ P, (1 + p ^ e p)) < 2 ^ P.card * (2 * (∏ p ∈ P, p ^ e p) - (∏ p ∈ P, (1 + p ^ e p)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R43.H2 := by
  intro hpar ⟨K, gap⟩
  have hf := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha _ _ _ _ _ _
  let a := padicValNat 2 n
  let P := n.primeFactors.erase 2
  let e : ℕ → ℕ := fun p => n.factorization p
  have hn0 : n ≠ 0 := hn.2.ne'
  have he : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have ht : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, he]
    exact ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) ha)
  have hb : (∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ 0 < e p) := by
    intro p hp
    obtain ⟨hne, hm⟩ := mem_erase.mp hp
    have hp' := Nat.prime_of_mem_primeFactors hm
    exact ⟨hp', hne, hp'.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hm)⟩
  have hm : 2 ^ a * (∏ p ∈ P, p ^ e p) = n := by
    rw [← he]
    exact (mul_prod_erase _ (fun p => p ^ n.factorization p) ht).trans
      (prod_primeFactors_pow_self hn0)
  have hs : (1 + 2 ^ a) * (∏ p ∈ P, (1 + p ^ e p)) = 2 * n := by
    rw [← he]
    exact (mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) ht).trans
      (prod_eq_two_mul hn)
  have hk : P.card < K := by
    by_contra! hlarge
    have hd : (∏ p ∈ P, (1 + p ^ e p)) ∣ 2 ^ (a + 1) * (∏ p ∈ P, p ^ e p) := by
      rw [pow_succ', mul_assoc, hm, ← hs]
      exact dvd_mul_left _ _
    have hp : 0 < (∏ p ∈ P, (1 + p ^ e p)) := by
        exact prod_pos fun _ _ => by omega
    rw [← hm, add_mul, one_mul, mul_left_comm 2] at hs
    have hl : (∏ p ∈ P, (1 + p ^ e p)) < 2 * (∏ p ∈ P, p ^ e p) := by
      by_contra! h
      have := Nat.mul_le_mul_left (2 ^ a) h
      omega
    have hdif : 2 ^ a * (2 * (∏ p ∈ P, p ^ e p) - (∏ p ∈ P, (1 + p ^ e p))) = (∏ p ∈ P, (1 + p ^ e p)) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    have hcard : P.card ≤ a + 1 := by
      have hdiv : 2 ^ P.card ∣ 2 * n := by
        rw [← hm, mul_left_comm]
        rw [← hs]
        exact (hpar P e hb).trans (dvd_add (dvd_refl _) (dvd_mul_left _ _))
      have hv := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdiv
      rw [padicValNat.mul (by decide) hn0, padicValNat_self, add_comm] at hv
      exact hv
    apply (gap P e hb hlarge ⟨a + 1, hd⟩ hl).not_ge
    calc
      _ ≤ 2 ^ (a + 1) * (2 * (∏ p ∈ P, p ^ e p) - (∏ p ∈ P, (1 + p ^ e p))) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcard)
      _ = _ := by rw [pow_succ', mul_assoc, hdif]
  have hc : n.primeFactors.card ≤ K := by
    unfold P at hk
    rw [card_erase_of_mem ht] at hk
    omega
  apply hA
  exact ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hc) ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R43_H2_R1
