import OMAReductions.R_Erdos1052_erdos_1052_R13_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R13_H2_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R13 hiding H1 H2 H3 main

-- Majorize each factor by q² / (q² - 1) and telescope over all integers from 5.
def H1 : Prop :=
  ∀ (S : Finset ℕ) (e : ℕ → ℕ), (∀ q ∈ S, 5 ≤ q ∧ 2 ≤ e q) →
    ∏ q ∈ S, (1 + 1 / ((q ^ e q : ℕ) : ℚ)) ≤ 5 / 4

-- With a single factor of 3, at most one Euler factor can supply a multiple of 3.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    B ≤ padicValNat 2 n → n.factorization 3 = 1 →
    (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3) = 1 →
    ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p ∧ n.factorization p = 1),
      (1 + 1 / (p : ℚ)) ≤ 7 / 6

-- A repeated 3 contributes at most 10/9, permitting a larger simple-prime product.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    B ≤ padicValNat 2 n → 2 ≤ n.factorization 3 →
    (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3) = n.factorization 3 →
    ∏ p ∈ n.primeFactors.filter (fun p => 5 ≤ p ∧ n.factorization p = 1),
      (1 + 1 / (p : ℚ)) ≤ 7 / 5

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R13_H2_R1.H2 := by
  rintro hr ⟨B, hb⟩ ⟨C, hc⟩
  refine ⟨max 6 (max B C), ?_⟩
  rintro n ⟨hn, he⟩ _ hd _ _ _
  by_contra! hlarge
  have ha : 6 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    omega
  have ht := Nat.prime_three.factorization_pos_of_dvd hn.ne' hd
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (Nat.prime_two.dvd_iff_one_le_factorization hn.ne').mpr (by omega), hn.ne'⟩
  have hthree : 3 ∈ n.primeFactors.erase 2 :=
    mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.ne'⟩⟩
  have hbal : (∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 3) =
      n.factorization 3 := by
    have h := congrArg (fun x : ℕ => x.factorization 3) he
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2), zero_add] at h
    exact h
  have hu : Erdos1052.IsUnitaryPerfect n := by
    rw [← sum_udiv_eq_prod hn.ne', ← sum_erase_add _ _ (self_mem_udiv hn.ne'),
      ← proper_eq_erase] at he
    exact ⟨by omega, hn⟩
  let S := n.primeFactors.filter (fun p => 5 ≤ p ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => 5 ≤ p ∧ 2 ≤ n.factorization p)
  have dis : Disjoint S R := by
    rw [disjoint_left]
    intro p hs hr'
    have := (mem_filter.mp hs).2.2
    have := (mem_filter.mp hr').2.2
    omega
  have split : (n.primeFactors.erase 2).erase 3 = S ∪ R := by
    ext p
    simp only [S, R, mem_filter, mem_union, mem_erase]
    constructor
    · rintro ⟨h3, h2, hp⟩
      have pp := Nat.prime_of_mem_primeFactors hp
      have := pp.two_le
      have := Nat.odd_iff.mp (pp.odd_of_ne_two h2)
      have := pp.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp)
      by_cases h : n.factorization p = 1
      · exact Or.inl ⟨hp, by omega, h⟩
      · exact Or.inr ⟨hp, by omega, by omega⟩
    · rintro (⟨hp, h, _⟩ | ⟨hp, h, _⟩) <;> exact ⟨by omega, by omega, hp⟩
  let f := fun p : ℕ => 1 + 1 / ((p ^ n.factorization p : ℕ) : ℚ)
  have e : ∏ p ∈ n.primeFactors, f p = 2 := rational_unitary_euler hu
  rw [← mul_prod_erase _ _ htwo, ← mul_prod_erase _ _ hthree, split, prod_union dis] at e
  have sf : ∏ p ∈ S, f p = ∏ p ∈ S, (1 + 1 / (p : ℚ)) := by
    refine prod_congr rfl fun p hp => ?_
    simp only [f, (mem_filter.mp hp).2.2, pow_one]
  have fr : ∏ p ∈ R, f p ≤ 5 / 4 := hr R n.factorization fun p hp => (mem_filter.mp hp).2
  have fnn : ∀ p : ℕ, 0 ≤ f p := by intro p; unfold f; positivity
  have sn := prod_nonneg (s := S) (fun p _ => fnn p)
  have rn := prod_nonneg (s := R) (fun p _ => fnn p)
  have bound (p k : ℕ) (hp : 0 < p) (hk : k ≤ n.factorization p) :
      f p ≤ 1 + 1 / ((p ^ k : ℕ) : ℚ) := by
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_right hp hk)) _
  have a : f 2 ≤ 65 / 64 := by convert bound 2 6 (by decide) ha using 1 <;> norm_num
  have finish (x y : ℚ) (hx : f 3 ≤ x) (hy : ∏ p ∈ S, f p ≤ y)
      (lt : 65 / 64 * (x * (y * (5 / 4))) < 2) : False := by
    have h := mul_le_mul a (mul_le_mul hx (mul_le_mul hy fr rn (sn.trans hy))
      (mul_nonneg sn rn) ((fnn 3).trans hx))
      (mul_nonneg (fnn 3) (mul_nonneg sn rn)) (by norm_num)
    exact (h.trans_lt lt).ne e
  by_cases h : n.factorization 3 = 1
  · apply finish (4 / 3) (7 / 6)
    · norm_num [f, h]
    · rw [sf]
      exact hb n hn he (by omega) h (hbal.trans h)
    · norm_num
  · apply finish (10 / 9) (7 / 5)
    · convert bound 3 2 (by decide) (by omega) using 1 <;> norm_num
    · rw [sf]
      exact hc n hn he (by omega) (by omega) hbal
    · norm_num

end OMA.R_Erdos1052_erdos_1052_R13_H2_R1_H2_R1
