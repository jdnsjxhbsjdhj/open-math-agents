import OMAStatements.S_oeis_a051470
import Mathlib

namespace OMA_Helpers
open OMA.S_oeis_a051470

lemma lam_eq (n : ℕ) : liouville n = ArithmeticFunction.liouville n := by
  by_cases h : n = 0
  · subst h; simp [liouville]
  · rw [ArithmeticFunction.liouville_apply h, ArithmeticFunction.cardFactors_apply]
    simp [liouville, h]

lemma div_sum (n : ℕ) : n ≠ 0 →
    ∑ d ∈ n.divisors, ArithmeticFunction.liouville d = if IsSquare n then 1 else 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd rfl h
  | one => intro _; simp [ArithmeticFunction.liouville_apply_one]
  | prime_pow p k hp hk =>
    intro _
    rw [Nat.sum_divisors_prime_pow hp]
    have h1 : ∀ i ∈ Finset.range (k+1),
        ArithmeticFunction.liouville (p ^ i) = (-1 : ℤ) ^ i := by
      intro i _
      rw [ArithmeticFunction.liouville_apply (pow_ne_zero _ hp.ne_zero),
        ArithmeticFunction.cardFactors_apply_prime_pow hp]
    rw [Finset.sum_congr rfl h1, neg_one_geom_sum]
    have h2 : IsSquare (p ^ k) ↔ Even k := by
      constructor
      · rintro ⟨r, hr⟩
        have := congrArg (fun x => x.factorization p) hr
        have hr0 : r ≠ 0 := by
          rintro rfl
          exact pow_ne_zero k hp.ne_zero (by simpa using hr)
        simp [Nat.factorization_mul hr0 hr0, hp.factorization_self] at this
        exact ⟨_, this⟩
      · intro h; exact h.isSquare_pow p
    by_cases h : Even k <;> simp [h2, h, Nat.even_add_one]
  | coprime a b ha hb hab iha ihb =>
    intro _
    have hm := ArithmeticFunction.isMultiplicative_liouville.mul
      ArithmeticFunction.isMultiplicative_zeta.natCast (R := ℤ)
    have key := hm.map_mul_of_coprime hab
    simp only [ArithmeticFunction.coe_mul_zeta_apply] at key
    rw [key, iha (by omega), ihb (by omega)]
    have h2 : IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
      constructor
      · rintro ⟨r, hr⟩
        rw [← sq] at hr
        obtain ⟨c, hc⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hab) hr
        obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.2 hab.symm)
          ((mul_comm b a).trans hr)
        exact ⟨⟨c, by rw [hc, sq]⟩, ⟨d, by rw [hd, sq]⟩⟩
      · rintro ⟨h, h'⟩; exact h.mul h'
    by_cases h : IsSquare a <;> by_cases h' : IsSquare b <;> simp [h2, h, h']

lemma L_succ (m : ℕ) : liouvilleSum (m+1) = liouvilleSum m + liouville (m+1) := by
  unfold liouvilleSum
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma L_zero : liouvilleSum 0 = 0 := by simp [liouvilleSum]

lemma sqrt_step (m : ℕ) :
    ((Nat.sqrt (m+1) : ℕ) : ℤ) = Nat.sqrt m + if IsSquare (m+1) then 1 else 0 := by
  have h1 := Nat.sqrt_le m
  have h2 := Nat.lt_succ_sqrt m
  simp only [Nat.succ_eq_add_one] at h2
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    rw [hr, Nat.sqrt_eq]
    have : m.sqrt < r := by by_contra hc; push Not at hc; nlinarith
    have : r ≤ m.sqrt + 1 := by by_contra hc; push Not at hc; nlinarith
    omega
  · have : m.sqrt = (m+1).sqrt := by
      rw [Nat.eq_sqrt]
      refine ⟨by omega, ?_⟩
      have : m + 1 ≠ (m.sqrt+1)*(m.sqrt+1) := fun e => h ⟨_, e⟩
      omega
    rw [← this]; simp

lemma hyper (m : ℕ) : ∑ d ∈ Finset.Icc 1 m, liouvilleSum (m / d) = (Nat.sqrt m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : ∑ d ∈ Finset.Icc 1 (m+1), liouvilleSum (m / d) = (Nat.sqrt m : ℤ) := by
      rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.div_eq_of_lt (by omega), L_zero, add_zero]
    have h2 : ∀ d ∈ Finset.Icc 1 (m+1), liouvilleSum ((m+1) / d) =
        liouvilleSum (m / d) +
          if d ∣ m+1 then ArithmeticFunction.liouville ((m+1)/d) else 0 := by
      intro d _
      by_cases h : d ∣ m+1
      · rw [if_pos h, ← lam_eq, Nat.succ_div, if_pos h, L_succ]
      · rw [if_neg h, Nat.succ_div, if_neg h]; simp
    rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, h1, sqrt_step, ← div_sum _ (by omega),
      ← Nat.sum_div_divisors, ← Finset.sum_filter]
    congr 1

lemma lam_cases (m : ℕ) : liouville (m+1) = 1 ∨ liouville (m+1) = -1 := by
  simp only [liouville, Nat.succ_ne_zero, if_false]
  exact neg_one_pow_eq_or ℤ _

lemma ivt (r : ℤ) (hr : 1 ≤ r) (m : ℕ) : r ≤ liouvilleSum m →
    ∃ k, 1 ≤ k ∧ k ≤ m ∧ liouvilleSum k = r := by
  induction m with
  | zero => intro h; rw [L_zero] at h; omega
  | succ m ih =>
    intro h
    by_cases h' : r ≤ liouvilleSum m
    · obtain ⟨k, a, b, c⟩ := ih h'
      exact ⟨k, a, by omega, c⟩
    · refine ⟨m+1, by omega, le_rfl, ?_⟩
      have := L_succ m
      rcases lam_cases m with e | e <;> omega

lemma hit_le {r : ℤ} {m k : ℕ} (h : IsFirstHit r m) (hk : 1 ≤ k) (e : liouvilleSum k = r) :
    m ≤ k := by
  by_contra hc
  exact h.2.2 k hk (by omega) e

lemma small : ∀ m : ℕ, m ≤ 100 → 2 ≤ m → liouvilleSum m ≤ 0 := by
  decide +kernel

end OMA_Helpers

open OMA_Helpers OMA.S_oeis_a051470 in
theorem OMA.solution : type_of% @OMA.S_oeis_a051470.main := by
  refine ⟨hyper, ⟨le_rfl, by simp [liouvilleSum, liouville], fun k _ _ => by omega⟩,
    ?_, ?_, ?_, fun m h h' => small m h' h⟩
  · intro m r _ hr h
    classical
    have hex : ∃ k, 1 ≤ k ∧ liouvilleSum k = r := by
      obtain ⟨k, a, _, c⟩ := ivt r hr m h
      exact ⟨k, a, c⟩
    have hf : IsFirstHit r (Nat.find hex) :=
      ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2,
        fun k hk hlt e => Nat.find_min hex hlt ⟨hk, e⟩⟩
    refine ⟨Nat.find hex, ⟨?_, hf⟩, ?_⟩
    · obtain ⟨k, a, b, c⟩ := ivt r hr m h
      exact (hit_le hf a c).trans b
    · rintro y ⟨_, hy⟩
      exact le_antisymm (hit_le hy hf.1 hf.2.1) (hit_le hf hy.1 hy.2.1)
  · intro n₁ n₂ m₁ m₂ h1 h2 a b
    obtain ⟨k, hk, hk', e⟩ := ivt n₁ h1 m₂ (by rw [b.2.1]; omega)
    have h3 := hit_le a hk e
    have h4 : m₁ ≠ m₂ := by
      rintro rfl
      have := a.2.1
      have := b.2.1
      omega
    omega
  · intro n m hn h
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by have := h.1; omega⟩
    have hs := L_succ j
    have hL := h.2.1
    rw [Nat.add_sub_cancel]
    rcases lam_cases j with e | e
    · refine ⟨by omega, ?_⟩
      simp only [liouville, Nat.succ_ne_zero, if_false] at e
      exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 e
    · exfalso
      obtain ⟨k, hk, hk', e'⟩ := ivt n (by omega) j (by omega)
      have := hit_le h hk e'
      omega
