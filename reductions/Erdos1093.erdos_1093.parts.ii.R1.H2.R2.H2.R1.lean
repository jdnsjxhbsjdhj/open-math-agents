import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2

/-!
A short interval sieve with one common modulus. The elementary H1 follows
by bounding the product of three integers by their lcm times their three
pairwise gcds. Each gcd divides a nonzero difference of size below k.
H2 asks for a uniform exclusion using only first base-p digits and divisors
of a single integer. Its cubic cutoff reduces the search to roughly the
cube root of that integer times k.
-/

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2_H2_R1

open Nat Finset

def H1 : Prop :=
  ∀ M k n a b c : ℕ, 0 < M →
    n - k < a → a ≤ n → n - k < b → b ≤ n → n - k < c → c ≤ n →
    a ≠ b → a ≠ c → b ≠ c → a ∣ M → b ∣ M → c ∣ M →
    (n - k)^3 ≤ M * k^3

def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let M := k * Nat.lcmUpto (k - 1)
    ∀ n : ℕ, 2 * k ≤ n → (n - k)^3 ≤ M * k^3 →
      (∀ p : ℕ, p.Prime → p ≤ k → k % p ≤ n % p) →
      ((range k).filter fun i => n - i ∣ M).card ≤ 2

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2.H2 := by
  intro hbound
  rintro ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro k hk row candidates n _ hkn hc
  let M := k * Nat.lcmUpto (k - 1)
  have hsub : ((range k).filter fun i => n - i ∣ row i) ⊆
      ((range k).filter fun i => n - i ∣ M) := by
    intro i hi
    obtain ⟨hir, hd⟩ := Finset.mem_filter.mp hi
    have hik := mem_range.mp hir
    exact Finset.mem_filter.mpr ⟨hir, hd.trans (Nat.mul_dvd_mul_left k
      (Chebyshev.choose_dvd_lcmUpto (by omega)))⟩
  apply le_trans (card_le_card hsub)
  by_contra! hmany
  obtain ⟨i,j,l,hi,hj,hl,hij,hil,hjl⟩ := Finset.two_lt_card_iff.mp hmany
  simp only [Finset.mem_filter, mem_range] at hi hj hl
  have hm : 0 < M := Nat.mul_pos (by omega) (Nat.lcmUpto_pos _)
  have hb := hbound M k n (n-i) (n-j) (n-l) hm
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hi.2 hj.2 hl.2
  apply hmany.not_ge (hK k hk n hkn hb ?_)
  intro p hp hpk
  by_contra! hlt
  letI : Fact p.Prime := ⟨hp⟩
  have he := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := k) (p := p)
  rw [Nat.choose_eq_zero_of_lt hlt, zero_mul] at he
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, hp, Nat.modEq_zero_iff_dvd.mp he, hp.dvd_factorial.mpr hpk⟩) hc

end OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R2_H2_R1
