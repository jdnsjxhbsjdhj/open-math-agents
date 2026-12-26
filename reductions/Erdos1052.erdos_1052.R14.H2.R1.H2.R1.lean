import OMAReductions.R_Erdos1052_erdos_1052_R14_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R14_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R14 hiding H1 H2 main

-- For odd e the order of -p modulo r divides both e and r-1.
-- Raising -p to their gcd therefore already gives 1.
def H1 : Prop :=
  ∀ p r e : ℕ, r.Prime → Odd e → r ∣ p ^ e + 1 →
    r ∣ p ^ (Nat.gcd e (r - 1)) + 1

-- Linear factors of the shifted odd prime powers.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → Odd (n.factorization p) →
    ∀ r : ℕ, r.Prime → r % 8 = 7 → Odd (n.factorization r) →
    r ∣ p + 1 → padicValNat 2 (r + 1) ≤ B

-- Nonlinear factors require a common odd divisor d > 1 of e and r-1.
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → Odd (n.factorization p) →
    ∀ r : ℕ, r.Prime → r % 8 = 7 → Odd (n.factorization r) →
    ¬ r ∣ p + 1 → ∀ d : ℕ, 1 < d → d ∣ n.factorization p → d ∣ r - 1 →
    r ∣ p ^ d + 1 → padicValNat 2 (r + 1) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R14_H2_R1.H2 := by
  rintro h1 ⟨B, h2⟩ ⟨C, h3⟩
  refine ⟨max 2 (max B C), ?_⟩
  rintro n ⟨hn, eqn⟩ r hr he
  by_cases small : padicValNat 2 (r + 1) ≤ 2
  · exact small.trans (le_max_left _ _)
  have hd : 2 ^ 3 ∣ r + 1 :=
    (padicValNat_dvd_iff_le (by omega : r + 1 ≠ 0)).mpr (by omega)
  have h7 : r % 8 = 7 := by
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  have rp := Nat.prime_of_mem_primeFactors hr
  have rn : r ∣ n := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at he
    exact (by decide : ¬ Odd (0 : ℕ)) he
  have hprod : r ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [eqn]
    exact dvd_mul_of_dvd_right rn _
  obtain ⟨p, hp, hpr⟩ := (Prime.dvd_finsetProd_iff rp.prime
    (fun p : ℕ => 1 + p ^ n.factorization p)).mp hprod
  rw [Nat.add_comm] at hpr
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact not_seed_of_seven rp h7 _ hpr
  have ho : Odd (n.factorization p) := by
    rcases Nat.even_or_odd (n.factorization p) with ⟨k, hk⟩ | h
    · exfalso
      letI : Fact r.Prime := ⟨rp⟩
      rw [hk, pow_add] at hpr
      have hz : (p : ZMod r)^k * (p : ZMod r)^k + 1 = 0 := by
        simpa using (ZMod.natCast_eq_zero_iff _ r).mpr hpr
      have hs : IsSquare (-1 : ZMod r) := ⟨(p : ZMod r)^k, by linear_combination -hz⟩
      have := ZMod.exists_sq_eq_neg_one_iff.mp hs
      omega
    · exact h
  apply le_trans _ (le_max_right 2 (max B C))
  by_cases lin : r ∣ p + 1
  · exact (h2 n hn eqn p hp hp2 ho r rp h7 he lin).trans (le_max_left _ _)
  let d := Nat.gcd (n.factorization p) (r - 1)
  have hdiv : r ∣ p ^ d + 1 := h1 p r _ rp ho hpr
  have hgt : 1 < d := by
    have hpos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
    by_contra h
    rw [show d = 1 by omega, pow_one] at hdiv
    exact lin hdiv
  exact (h3 n hn eqn p hp hp2 ho r rp h7 he lin d hgt
    (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _) hdiv).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R14_H2_R1_H2_R1
