import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1

-- For even x >= 2 and a prime q > x + 1, put A = (x ^ q + 1) / (x + 1).
-- Since (x + 1) * A = x ^ q + 1 = 1 (mod 2x) and x + 1 is not 1 mod 2x, A is not 1 mod 2x,
-- so some prime factor p of A is not 1 mod 2x. If p < q, then x has order dividing both
-- 2q and p - 1 modulo p, hence x ^ 2 = 1 mod p: x = 1 gives p | 2 (but x ^ q + 1 is odd), and
-- x = -1 gives A = q mod p (A is the alternating geometric sum), so p = q. Hence q <= p.

namespace OMA.P_Erdos1052_R6_cyclo

open Finset

theorem list_prod_modeq_one (m : ℕ) :
    ∀ l : List ℕ, (∀ p ∈ l, p ≡ 1 [MOD m]) → l.prod ≡ 1 [MOD m]
  | [], _ => by
    rw [List.prod_nil]
  | a :: l, h => by
    rw [List.prod_cons]
    have ha : a ≡ 1 [MOD m] := h a (by simp)
    have hl := list_prod_modeq_one m l (fun p hp => h p (by simp [hp]))
    simpa using ha.mul hl

end OMA.P_Erdos1052_R6_cyclo

open OMA.P_Erdos1052_R6_cyclo Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R2_H1_R1.H1 := by
  intro x q hx2 hxe hq hxq
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have hdvd : x + 1 ∣ x ^ q + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow x 1 hqodd
    simpa using this
  obtain ⟨A, hA⟩ := hdvd
  -- hA : x ^ q + 1 = (x + 1) * A
  have hA0 : A ≠ 0 := by
    rintro rfl
    simp at hA
  -- the integer form of A
  have hAint : ((A : ℕ) : ℤ) = ∑ i ∈ range q, (-(x : ℤ)) ^ i := by
    have hg := geom_sum_mul (-(x : ℤ)) q
    rw [Odd.neg_pow hqodd] at hg
    have hAz : ((x : ℤ) + 1) * (A : ℤ) = (x : ℤ) ^ q + 1 := by
      exact_mod_cast hA.symm
    have hx1 : ((x : ℤ) + 1) ≠ 0 := by positivity
    apply mul_left_cancel₀ hx1
    rw [hAz]
    linear_combination hg
  -- 2x divides x ^ q
  have h2x : 2 * x ∣ x ^ q := by
    obtain ⟨y, hy⟩ := hxe
    have hq2 : 2 ≤ q := hq.two_le
    refine ⟨y * x ^ (q - 2), ?_⟩
    have : x ^ q = x * x * x ^ (q - 2) := by
      rw [← pow_two, ← pow_add]
      congr 1
      omega
    rw [this, hy]
    ring
  have hmodA : ¬ A ≡ 1 [MOD 2 * x] := by
    intro hA1
    have h1 : (x + 1) * A ≡ (x + 1) * 1 [MOD 2 * x] := hA1.mul_left (x + 1)
    have h2 : x ^ q + 1 ≡ 0 + 1 [MOD 2 * x] :=
      (Nat.modEq_zero_iff_dvd.mpr h2x).add_right 1
    rw [← hA] at h1
    have h3 := h1.symm.trans h2
    have e1 : (x + 1) * 1 % (2 * x) = x + 1 := by
      rw [mul_one]
      exact Nat.mod_eq_of_lt (by omega)
    have e2 : (0 + 1) % (2 * x) = 1 := by
      rw [zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    unfold Nat.ModEq at h3
    omega
  -- a prime factor of A which is not 1 mod 2x
  obtain ⟨p, hpl, hpm⟩ : ∃ p ∈ A.primeFactorsList, ¬ p ≡ 1 [MOD 2 * x] := by
    by_contra hall
    push Not at hall
    have := list_prod_modeq_one (2 * x) A.primeFactorsList hall
    rw [Nat.prod_primeFactorsList hA0] at this
    exact hmodA this
  have hpp : p.Prime := Nat.prime_of_mem_primeFactorsList hpl
  have hpA : p ∣ A := Nat.dvd_of_mem_primeFactorsList hpl
  have hpN : p ∣ x ^ q + 1 := hA ▸ Dvd.dvd.mul_left hpA (x + 1)
  have hres : p % (2 * x) ≠ 1 := by
    intro h
    apply hpm
    unfold Nat.ModEq
    rw [h, Nat.mod_eq_of_lt (by omega)]
  refine ⟨p, hpp, hpN, hres, ?_⟩
  by_contra hpq
  push Not at hpq
  -- p is odd
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hxq2 : 2 ∣ x ^ q := (even_iff_two_dvd.mp hxe).trans (dvd_pow_self x hq.ne_zero)
    have := (Nat.dvd_add_right hxq2).mp hpN
    omega
  have := Fact.mk hpp
  set z : ZMod p := (x : ZMod p) with hz
  have hzq : z ^ q = -1 := by
    have h0 : ((x ^ q + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpN
    push_cast at h0
    rw [hz]
    linear_combination h0
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne_zero] at hzq
    have : (1 : ZMod p) = 0 := by linear_combination hzq
    exact one_ne_zero this
  have hz2q : z ^ (2 * q) = 1 := by
    rw [mul_comm, pow_mul, hzq]
    norm_num
  have hzp : z ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hz0
  have ho1 : orderOf z ∣ 2 * q := orderOf_dvd_of_pow_eq_one hz2q
  have ho2 : orderOf z ∣ p - 1 := orderOf_dvd_of_pow_eq_one hzp
  have hqo : ¬ q ∣ orderOf z := by
    intro h
    have := Nat.le_of_dvd (by have := hpp.two_le; omega) (h.trans ho2)
    omega
  have hcop : Nat.Coprime (orderOf z) q :=
    (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqo))
  have ho3 : orderOf z ∣ 2 := hcop.dvd_of_dvd_mul_right ho1
  have hzsq : z ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp ho3
  have hfac : (z - 1) * (z + 1) = 0 := by linear_combination hzsq
  rcases mul_eq_zero.mp hfac with h | h
  · -- z = 1
    have hz1 : z = 1 := sub_eq_zero.mp h
    rw [hz1, one_pow] at hzq
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hzq
    have := (ZMod.natCast_eq_zero_iff _ _).mp h2
    have := Nat.le_of_dvd (by norm_num) this
    have := hpp.two_le
    omega
  · -- z = -1
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left h
    have hAz : ((A : ℕ) : ZMod p) = (q : ZMod p) := by
      have hc := congrArg (fun t : ℤ => (t : ZMod p)) hAint
      simp only [Int.cast_natCast] at hc
      rw [hc]
      push_cast
      rw [← hz, hz1, neg_neg]
      simp
    have hA0' : ((A : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpA
    rw [hA0'] at hAz
    have hpq' : p ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp hAz.symm
    have := (Nat.prime_dvd_prime_iff_eq hpp hq).mp hpq'
    omega
