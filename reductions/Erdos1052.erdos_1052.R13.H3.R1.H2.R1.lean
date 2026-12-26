import OMAReductions.R_Erdos1052_erdos_1052_R13_H3_R1

/-! Reduce the valuation bound to estimates for repeated factors and small simple primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R13_H3_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R13 hiding H1 H2 H3 main

-- Majorize by the telescoping product of q²/(q² - 1) over integers q ≥ 5.
def H1 : Prop :=
  ∀ (R : Finset ℕ) (e : ℕ → ℕ), (∀ q ∈ R, 5 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ R, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 5 / 4

-- Local prime multiplicities. Only simple primes up to a linear cutoff
-- enter the reciprocal sum. Here a denotes the exponent of two.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n a : ℕ, 0 < n → ¬ 3 ∣ n → a = n.factorization 2 →
    B < a → a % 2 = 0 →
    (∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ∣ 2 * n) →
    (∀ q ∈ n.primeFactors, (2 * n).factorization q =
      ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q) →
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      p ≤ 12 * (a + 2)), (1 / (p : ℚ)) ≤ 1 / 4

lemma product_bound (S : Finset ℕ) :
    (1 - ∑ p ∈ S, (1 / (p : ℚ))) * ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [sum_insert hp, prod_insert hp, ← mul_assoc]
    have hs : 0 ≤ ∑ q ∈ S, (1 / (q : ℚ)) := sum_nonneg fun _ _ => by positivity
    have hx : 0 ≤ 1 / (p : ℚ) := by positivity
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => by positivity)) ih
    nlinarith [mul_nonneg hs hx]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R13_H3_R1.H2 := by
  rintro hr ⟨B, hb⟩
  refine ⟨B, ?_⟩
  rintro n ⟨hn, he⟩ h3 hev ha _ _ _ hrep
  by_contra! hlarge
  let a := padicValNat 2 n
  have hf : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have hu : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_, hn⟩
    rw [← sum_udiv_eq_prod hn.ne', ← sum_erase_add _ _ (self_mem_udiv hn.ne'),
      ← proper_eq_erase] at he
    omega
  have hsmall := hb n a hn h3 hf.symm hlarge hev
    (fun p hp => by
      rw [← he]
      exact dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hp)
    (fun q _ => by
      rw [← he, Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply])
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  let T := S.filter (fun p => ¬ p ≤ 12 * (a + 2))
  have hc : T.card ≤ a + 2 :=
    (card_le_card ((filter_subset _ _).trans (show S ⊆ n.primeFactors from
      filter_subset _ _))).trans (card_primeFactors_le_any hu)
  have ht : ∑ p ∈ T, (1 / (p : ℚ)) ≤ 1 / 12 := by
    calc
      _ ≤ ∑ _p ∈ T, (1 / (12 * ((a : ℚ) + 2))) := by
        refine sum_le_sum fun p hp => one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast le_of_not_ge (mem_filter.mp hp).2
      _ = (T.card : ℚ) / (12 * ((a : ℚ) + 2)) := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        linarith [show (T.card : ℚ) ≤ (a : ℚ) + 2 by exact_mod_cast hc]
  have hs : ∑ p ∈ S, (1 / (p : ℚ)) ≤ 1 / 3 := by
    rw [← sum_filter_add_sum_filter_not S (fun p => p ≤ 12 * (a + 2))]
    change (∑ p ∈ S.filter (fun p => p ≤ 12 * (a + 2)), (1 / (p : ℚ))) +
      (∑ p ∈ T, (1 / (p : ℚ))) ≤ _
    unfold S
    rw [filter_filter]
    simp only [and_assoc]
    linarith
  have hsp : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ 3 / 2 := by
    have hnn : 0 ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)) := prod_nonneg fun _ _ => by positivity
    nlinarith [product_bound S, mul_le_mul_of_nonneg_right hs hnn]
  have h2 : 2 ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hn.ne'⟩
    apply (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr
    rw [hf]
    exact le_trans (by decide : 1 ≤ 16) ha
  have hd : Disjoint S R := by
    rw [disjoint_left]
    intro p hp hq
    have := (mem_filter.mp hp).2.2
    have := (mem_filter.mp hq).2.2
    omega
  have hun : n.primeFactors.erase 2 = S ∪ R := by
    ext p
    simp only [S, R, mem_erase, mem_union, mem_filter]
    have hpos : p ∈ n.primeFactors → 0 < n.factorization p := fun hp =>
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.ne'
        (Nat.dvd_of_mem_primeFactors hp)
    grind
  have heul := rational_unitary_euler hu
  rw [← insert_erase h2, prod_insert (notMem_erase 2 _), hun, prod_union hd, hf] at heul
  have hpow : (16 : ℚ) ≤ ((2 ^ a : ℕ) : ℚ) := by
    exact_mod_cast (show 16 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4 ≤ a from le_trans (by decide : 4 ≤ 16) ha))
  have ht2 : 1 + 1 / ((2 ^ a : ℕ) : ℚ) ≤ 17 / 16 := by
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 16) hpow]
  have hrp := hr R n.factorization fun q hq =>
    ⟨(hrep q hq).1, (mem_filter.mp hq).2.2⟩
  have hse : ∏ p ∈ S, (1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)) =
      ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    refine prod_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2.2, pow_one]
  rw [hse] at heul
  have hsr := mul_le_mul hsp hrp (prod_nonneg fun _ _ => by positivity) (by norm_num)
  have htotal := mul_le_mul ht2 hsr
    (mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun _ _ => by positivity))
    (by norm_num)
  rw [heul] at htotal
  norm_num at htotal

end OMA.R_Erdos1052_erdos_1052_R13_H3_R1_H2_R1
