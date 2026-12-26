import OMAReductions.R_Erdos1052_erdos_1052_R16_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R16_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R16 hiding H1 H2 H3 main

-- The sole factor of 3 comes either from 2^a + 1 or from the residual product.
-- In the first case a cannot be 3 mod 6 since 9 divides 2^3 + 1.
def H1 : Prop :=
  ∀ a P M : ℕ, ¬ 3 ∣ M →
    (1 + 2 ^ a) * P = 3 * 2 ^ (a - 1) * M →
    (Even a ∧ 3 ∣ P ∧ ¬ 9 ∣ P) ∨ (Odd a ∧ ¬ 3 ∣ a ∧ ¬ 3 ∣ P)

-- For prime powers supported away from 6, form the deficit D = 3M - 2P.
-- Bound the support when this positive deficit divides P with dyadic quotient.
def H2 : Prop :=
  ∃ K : ℕ, ∀ (S : Finset ℕ) (e : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ 0 < e p) →
    let M := ∏ p ∈ S, p ^ e p
    let P := ∏ p ∈ S, (1 + p ^ e p)
    let D := 3 * M - 2 * P
    0 < D → D ∣ P →
    (∃ b : ℕ, 3 ≤ b ∧ P / D = 2 ^ b ∧
      ((Even (b + 1) ∧ 3 ∣ P ∧ ¬ 9 ∣ P) ∨
       (Odd (b + 1) ∧ ¬ 3 ∣ (b + 1) ∧ ¬ 3 ∣ P))) →
    S.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R16_H2_R1.H2 := by
  rintro h₁ ⟨K, h₂⟩
  have hf := (Set.finite_Iic (K + 2)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  rintro n ⟨hn, he⟩ ha h3 _ _ _ _
  have hu : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_, hn⟩
    rw [← sum_udiv_eq_prod hn.ne', ← sum_erase_add _ _ (self_mem_udiv hn.ne'),
      ← proper_eq_erase] at he
    omega
  have ht := Nat.factorization_def n Nat.prime_two
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hthree : 3 ∈ n.primeFactors.erase 2 := by
    rw [mem_erase, ← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  let S := (n.primeFactors.erase 2).erase 3
  have hs : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 ∧ 0 < n.factorization p := by
    intro p hp
    obtain ⟨hp3, hp'⟩ := mem_erase.mp hp
    obtain ⟨hp2, hm⟩ := mem_erase.mp hp'
    have hpP := Nat.prime_of_mem_primeFactors hm
    exact ⟨hpP, hp2, hp3, hpP.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hm)⟩
  let M := ∏ p ∈ S, p ^ n.factorization p
  let P := ∏ p ∈ S, (1 + p ^ n.factorization p)
  let a := padicValNat 2 n
  have hm : ¬ 3 ∣ M := by
    have sub : S ⊆ n.primeFactors :=
      (erase_subset _ _).trans (erase_subset _ _)
    intro hd
    have hmem := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, ppart_ne_zero sub⟩
    rw [primeFactors_ppart sub] at hmem
    exact (hs 3 hmem).2.2.1 rfl
  have hn' : 2 ^ a * (3 * M) = n := by
    have eq := prod_primeFactors_pow_self hn.ne'
    rw [← mul_prod_erase _ _ htwo, ← mul_prod_erase _ _ hthree, ht, h3, pow_one] at eq
    exact eq
  have he' : (1 + 2 ^ a) * (4 * P) = 2 * n := by
    rw [← mul_prod_erase _ _ htwo, ← mul_prod_erase _ _ hthree, ht, h3, pow_one] at he
    exact he
  have hb : a - 1 + 1 = a := by unfold a; omega
  have hp : 2 ^ a = 2 ^ (a - 1) * 2 := by rw [← pow_succ, hb]
  have eq : (1 + 2 ^ a) * P = 3 * 2 ^ (a - 1) * M := by
    rw [← hn', hp] at he'
    rw [hp]
    linarith
  have hres := h₁ a P M hm eq
  let D := 3 * M - 2 * P
  have hd : D * 2 ^ (a - 1) = P := by
    unfold D
    rw [Nat.sub_mul]
    rw [hp] at eq
    exact Nat.sub_eq_of_eq_add (by linarith)
  have hdpos : 0 < D := by
    have pp : 0 < P := prod_pos fun _ _ => by positivity
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hd
    omega
  have hc : S.card ≤ K := by
    apply h₂ S (fun p => n.factorization p) hs hdpos ⟨_, hd.symm⟩
    refine ⟨a - 1, by unfold a; omega, ?_, by rw [hb]; exact hres⟩
    change P / D = _
    exact Nat.div_eq_of_eq_mul_right hdpos hd.symm
  unfold S at hc
  rw [card_erase_of_mem hthree, card_erase_of_mem htwo] at hc
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card)
    (Set.mem_Iic.mpr (by omega : n.primeFactors.card ≤ K + 2)) ⟨hu, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R16_H2_R1_H2_R1
