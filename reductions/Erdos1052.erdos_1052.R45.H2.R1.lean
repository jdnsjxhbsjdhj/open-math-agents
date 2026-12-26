import OMAReductions.R_Erdos1052_erdos_1052_R45

namespace OMA.R_Erdos1052_erdos_1052_R45_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R45

/-- Each local factor divisible by three consumes at least one power of three
in the unitary divisor sum. This statement is proved below. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => 3 ∣ 1 + p ^ n.factorization p)).card ≤
      padicValNat 3 n

/-- Bound the number of local factors prime to three. These come from 3 itself,
primes congruent to 1 modulo 3, and primes congruent to 2 with even exponent. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    (n.primeFactors.filter (fun p => ¬ 3 ∣ 1 + p ^ n.factorization p)).card ≤ K

/-- Control the exponent of three for fixed complementary count, only in the
case where three occurs. The bound may depend on the count. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n →
    3 ∣ n →
    (n.primeFactors.filter (fun p => ¬ 3 ∣ 1 + p ^ n.factorization p)).card = k →
    padicValNat 3 n ≤ B

theorem three_budget : H1 := by
  intro n hn
  let S := n.primeFactors.filter (fun p => 3 ∣ 1 + p ^ n.factorization p)
  have hd : 3 ^ S.card ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.prod_const]
    have hlocal : ∀ p ∈ S, 3 ∣ 1 + p ^ n.factorization p :=
      fun p hp => (mem_filter.mp hp).2
    exact (prod_dvd_prod_of_dvd _ _ hlocal).trans
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpos : 0 < n := hn.2
  have h := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hd
  rw [padicValNat.mul (by norm_num) hpos.ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at h
  exact h

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R45.H2 := by
  intro h1 ⟨K, h2⟩ h3
  choose B hB using h3
  let M := (range (K + 1)).sup B + K
  have hf : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 4 ≤ padicValNat 2 n}.Finite := by
    refine ((Set.finite_Iic M).biUnion fun k _ => finite_card_primeFactors k).subset ?_
    rintro n ⟨hn, ha⟩
    let k := (n.primeFactors.filter (fun p => ¬ 3 ∣ 1 + p ^ n.factorization p)).card
    have hk : k ≤ K := h2 n hn ha
    have hv : padicValNat 3 n ≤ B k := by
      by_cases hd : 3 ∣ n
      · exact hB k n hn ha hd rfl
      · rw [padicValNat.eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
    have hb : n.primeFactors.card ≤ M := by
      rw [← card_filter_add_card_filter_not (fun p => 3 ∣ 1 + p ^ n.factorization p)]
      exact Nat.add_le_add ((h1 n hn).trans (hv.trans
        (le_sup (f := B) (mem_range.mpr (Nat.lt_succ_of_le hk))))) hk
    exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hb) ⟨hn, rfl⟩
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn ha
  dsimp only
  intro _ _ _ _ _ _ _
  exact hA ⟨n, ⟨hn, ha⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R45_H2_R1
